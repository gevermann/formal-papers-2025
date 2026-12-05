module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruslan Nauryzbaev, Ivan Shestakov, Ualbai
   Umirbaev, "Chein Automorphisms of Free Metabelian Anticommutative Algebras",
   arXiv:2512.11688, https://arxiv.org/abs/2512.11688v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_11688.Jacobian
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# Linear Representation and Rank-1 / Rank-2 Automorphism Groups

Formalization of the linear representation $\mathrm{Aut}(A) \to^* GL_n(K)$ and Lemma 6 of Ruslan
Nauryzbaev, Ivan Shestakov, and Ualbai Umirbaev, *"Chein Automorphisms
of Free Metabelian Anticommutative Algebras"* (`arXiv:2512.11688v1`, Section 5).

## Main declarations

- **Linear representation and section**: `linearAutHom` ($\mathrm{Aut}(A) \to^* GL_n(K)$ with
  kernel $\mathrm{IAut}(A)$ in `ker_linearAutHom_eq_iaSubgroup`), `glToAut` ($GL_n(K) \to^*
  \mathrm{Aut}(A)$), `linearAutHom_comp_glToAut`, `linearAutHom_surjective`, and
  `glToAut_injective`.
- **Lemma 6 and rank-1 classification**: `lemma6_rankTwo_iaut_eq_bot`
  ($\mathrm{IAut}(A) = \{\mathrm{Id}\}$ for $n = 2$), `linearAutHom_rankTwo_injective`,
  `lemma6_rankTwo_aut_equiv_GL` ($\mathrm{Aut}(A) \simeq^* GL_2(K)$ for $n = 2$),
  `rankOne_aut_equiv_GL` ($\mathrm{Aut}(A) \simeq^* GL_1(K)$ for $n = 1$), and
  `rankOne_aut_equiv_units` ($\mathrm{Aut}(A) \simeq^* K^\times$ for $n = 1$).
- **Non-vacuity witness**: `rankTwo_aut_nonvacuous_witness`, witnessing non-commutativity
  (`gen K 1 * gen K 0 ≠ 0`) and nontrivial automorphisms in rank $n = 2$.

## Axioms

All results are proved strictly under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

open PaperLib

namespace Papers.arxiv_2512_11688

section RankTwo

private lemma matrix_map_mul_ringHom {m k l R S F : Type*} [Fintype k] [Semiring R] [Semiring S]
    [FunLike F R S] [RingHomClass F R S] (f : F) (A : Matrix m k R) (B : Matrix k l R) :
    (A * B).map f = A.map f * B.map f := by
  refine Matrix.ext fun i j ↦ ?_
  simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul]

private lemma matrix_map_one_ringHom {m R S F : Type*} [DecidableEq m] [Semiring R] [Semiring S]
    [FunLike F R S] [RingHomClass F R S] (f : F) :
    (1 : Matrix m m R).map f = 1 := by
  refine Matrix.ext fun i j ↦ ?_
  simp only [Matrix.map_apply, Matrix.one_apply, apply_ite f, map_one, map_zero]

private lemma augmentation_comp_inducedEndU_hom {K : Type*} {n : ℕ} [Field K]
    (φ : MetabelianAnticommAlg K n →ₙₐ[K] MetabelianAnticommAlg K n) :
    (FreeAlgebra.augmentation K (Fin n)).comp (inducedEndU φ) =
      FreeAlgebra.augmentation K (Fin n) := by
  apply FreeAlgebra.hom_ext
  funext i
  change FreeAlgebra.augmentation K (Fin n) (inducedEndU φ (FreeAlgebra.ι K i)) =
    FreeAlgebra.augmentation K (Fin n) (FreeAlgebra.ι K i)
  simp [inducedEndU_ι]

/-- The canonical group homomorphism $\mathrm{Aut}(A) \to^* GL_n(K)$ sending $\phi$ to the
invertible matrix of its induced linear action on $Y = A / A^2$ (equivalently the augmented
Jacobian matrix $J(\phi)^{\varepsilon}$). -/
@[expose] noncomputable def linearAutHom (K : Type*) (n : ℕ) [Field K] :
    (MetabelianAnticommAlg K n ≃ₙₐ[K] MetabelianAnticommAlg K n) →*
      Matrix.GeneralLinearGroup (Fin n) K where
  toFun φ :=
    have hmul :
        ∀ ψ : MetabelianAnticommAlg K n ≃ₙₐ[K] MetabelianAnticommAlg K n,
          (jacobian ψ.toNonUnitalAlgHom).map (FreeAlgebra.augmentation K (Fin n)) *
            (jacobian ψ.symm.toNonUnitalAlgHom).map (FreeAlgebra.augmentation K (Fin n)) = 1 := by
      intro ψ
      have hcomp :
          ψ.toNonUnitalAlgHom.comp ψ.symm.toNonUnitalAlgHom =
            NonUnitalAlgHom.id K (MetabelianAnticommAlg K n) :=
        FreeMetabelianAnticommAlgebra.hom_ext fun i ↦ ψ.apply_symm_apply (gen K i)
      have hjac := congrArg (fun X ↦ X.map (FreeAlgebra.augmentation K (Fin n)))
        (jacobian_comp ψ.toNonUnitalAlgHom ψ.symm.toNonUnitalAlgHom)
      rw [hcomp, jacobian_id, matrix_map_one_ringHom, matrix_map_mul_ringHom] at hjac
      have hmap :
          ((jacobian ψ.symm.toNonUnitalAlgHom).map (inducedEndU ψ.toNonUnitalAlgHom)).map
            (FreeAlgebra.augmentation K (Fin n)) =
          (jacobian ψ.symm.toNonUnitalAlgHom).map (FreeAlgebra.augmentation K (Fin n)) := by
        refine Matrix.ext fun i j ↦ ?_
        simp only [Matrix.map_apply]
        exact DFunLike.congr_fun (augmentation_comp_inducedEndU_hom ψ.toNonUnitalAlgHom) _
      rw [hmap] at hjac
      exact hjac.symm
    { val := (jacobian φ.toNonUnitalAlgHom).map (FreeAlgebra.augmentation K (Fin n))
      inv := (jacobian φ.symm.toNonUnitalAlgHom).map (FreeAlgebra.augmentation K (Fin n))
      val_inv := hmul φ
      inv_val := hmul φ.symm }
  map_one' := by
    refine Units.ext ?_
    change (jacobian (NonUnitalAlgHom.id K (MetabelianAnticommAlg K n))).map
      (FreeAlgebra.augmentation K (Fin n)) = 1
    rw [jacobian_id, matrix_map_one_ringHom]
  map_mul' φ ψ := by
    refine Units.ext ?_
    have hcomp :
        (φ * ψ).toNonUnitalAlgHom = φ.toNonUnitalAlgHom.comp ψ.toNonUnitalAlgHom := rfl
    change (jacobian ((φ * ψ).toNonUnitalAlgHom)).map (FreeAlgebra.augmentation K (Fin n)) =
      (jacobian φ.toNonUnitalAlgHom).map (FreeAlgebra.augmentation K (Fin n)) *
        (jacobian ψ.toNonUnitalAlgHom).map (FreeAlgebra.augmentation K (Fin n))
    rw [hcomp, jacobian_comp, matrix_map_mul_ringHom]
    congr 1
    refine Matrix.ext fun i j ↦ ?_
    simp only [Matrix.map_apply]
    exact DFunLike.congr_fun (augmentation_comp_inducedEndU_hom φ.toNonUnitalAlgHom) _

@[simp, grind =]
theorem linearAutHom_apply_val {K : Type*} {n : ℕ} [Field K]
    (φ : MetabelianAnticommAlg K n ≃ₙₐ[K] MetabelianAnticommAlg K n) :
    (linearAutHom K n φ).val =
      (jacobian φ.toNonUnitalAlgHom).map (FreeAlgebra.augmentation K (Fin n)) := rfl

/-- The kernel of `linearAutHom K n : Aut(A) →* GL_n(K)` is `iaSubgroup K n` ($\mathrm{IAut}(A)$).
-/
theorem ker_linearAutHom_eq_iaSubgroup (K : Type*) (n : ℕ) [Field K] :
    MonoidHom.ker (linearAutHom K n) = iaSubgroup K n := by
  ext φ
  rw [MonoidHom.mem_ker, Units.ext_iff, linearAutHom_apply_val, Units.val_one,
    jacobian_map_augmentation_eq_one_iff, mem_iaSubgroup_iff]
  rfl

private noncomputable def linearEndOfMatrix {K : Type*} {n : ℕ} [Field K]
    (M : Matrix (Fin n) (Fin n) K) :
    MetabelianAnticommAlg K n →ₙₐ[K] MetabelianAnticommAlg K n :=
  endOfTuple (fun j ↦ ∑ i : Fin n, M i j • gen K i)

private lemma linearEndOfMatrix_comp {K : Type*} {n : ℕ} [Field K]
    (M N : Matrix (Fin n) (Fin n) K) :
    (linearEndOfMatrix M).comp (linearEndOfMatrix N) = linearEndOfMatrix (M * N) := by
  refine FreeMetabelianAnticommAlgebra.hom_ext fun k ↦ ?_
  change linearEndOfMatrix M (linearEndOfMatrix N (gen K k)) = linearEndOfMatrix (M * N) (gen K k)
  simp only [linearEndOfMatrix, endOfTuple_gen, map_sum, map_smul, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsmul : ∀ j : Fin n, N j k • (M i j • gen K i) = (M i j * N j k) • gen K i := fun j ↦ by
    rw [smul_smul, mul_comm]
  simp_rw [hsmul, ← Finset.sum_smul, Matrix.mul_apply]

private lemma linearEndOfMatrix_one (K : Type*) (n : ℕ) [Field K] :
    linearEndOfMatrix (1 : Matrix (Fin n) (Fin n) K) =
      NonUnitalAlgHom.id K (MetabelianAnticommAlg K n) := by
  refine FreeMetabelianAnticommAlgebra.hom_ext fun k ↦ ?_
  change linearEndOfMatrix (1 : Matrix (Fin n) (Fin n) K) (gen K k) = gen K k
  simp [linearEndOfMatrix, Matrix.one_apply]

/-- The canonical group homomorphism $GL_n(K) \to^* \mathrm{Aut}(A)$ realizing invertible matrices
as linear automorphisms $x_j \mapsto \sum_i M_{ij} x_i$. -/
noncomputable def glToAut (K : Type*) (n : ℕ) [Field K] :
    Matrix.GeneralLinearGroup (Fin n) K →*
      (MetabelianAnticommAlg K n ≃ₙₐ[K] MetabelianAnticommAlg K n) where
  toFun M :=
    { linearEndOfMatrix M.val with
      invFun := linearEndOfMatrix M.inv
      left_inv := fun x ↦ by
        change ((linearEndOfMatrix M.inv).comp (linearEndOfMatrix M.val)) x = x
        rw [linearEndOfMatrix_comp, M.inv_val, linearEndOfMatrix_one]
        rfl
      right_inv := fun x ↦ by
        change ((linearEndOfMatrix M.val).comp (linearEndOfMatrix M.inv)) x = x
        rw [linearEndOfMatrix_comp, M.val_inv, linearEndOfMatrix_one]
        rfl }
  map_one' := by
    refine NonUnitalAlgEquiv.ext fun x ↦ ?_
    change linearEndOfMatrix (1 : Matrix (Fin n) (Fin n) K) x = x
    rw [linearEndOfMatrix_one]
    rfl
  map_mul' M N := by
    refine NonUnitalAlgEquiv.ext fun x ↦ ?_
    change linearEndOfMatrix (M.val * N.val) x =
      ((linearEndOfMatrix M.val).comp (linearEndOfMatrix N.val)) x
    rw [linearEndOfMatrix_comp]

@[simp, grind =]
theorem glToAut_apply_gen {K : Type*} {n : ℕ} [Field K]
    (M : Matrix.GeneralLinearGroup (Fin n) K) (j : Fin n) :
    glToAut K n M (gen K j) = ∑ i : Fin n, M.val i j • gen K i :=
  endOfTuple_gen _ j

/-- `glToAut K n` is a right inverse to `linearAutHom K n` for every rank `n : ℕ`. -/
@[simp, grind =]
theorem linearAutHom_comp_glToAut (K : Type*) (n : ℕ) [Field K]
    (M : Matrix.GeneralLinearGroup (Fin n) K) :
    linearAutHom K n (glToAut K n M) = M := by
  refine Units.ext (Matrix.ext fun i j ↦ ?_)
  rw [linearAutHom_apply_val, jacobian_map_augmentation]
  change (umirbaevRep K n (glToAut K n M (gen K j))).y i = M.val i j
  rw [glToAut_apply_gen]
  have hy_sum : ∀ (s : Finset (Fin n)) (g : Fin n → SemidirectYT K n),
      (∑ k ∈ s, g k).y i = ∑ k ∈ s, (g k).y i := by
    intro s g
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, SemidirectYT.add_y, Pi.add_apply, ih]
  rw [map_sum, hy_sum]
  simp [umirbaevRep_gen, Pi.single_apply]

/-- `linearAutHom K n : Aut(A) →* GL_n(K)` is surjective for all `n : ℕ`. -/
theorem linearAutHom_surjective (K : Type*) (n : ℕ) [Field K] :
    Function.Surjective (linearAutHom K n) :=
  fun M ↦ ⟨glToAut K n M, linearAutHom_comp_glToAut K n M⟩

/-- `glToAut K n : GL_n(K) →* Aut(A)` is injective for all `n : ℕ`. -/
theorem glToAut_injective (K : Type*) (n : ℕ) [Field K] :
    Function.Injective (glToAut K n) :=
  Function.HasLeftInverse.injective ⟨linearAutHom K n, linearAutHom_comp_glToAut K n⟩

/-- **Lemma 6 (`\label{l6}`, triviality of $\mathrm{IAut}(A)$ in rank $2$)**: for $n = 2$,
$\mathrm{IAut}(A) = \{\mathrm{Id}\}$. -/
theorem lemma6_rankTwo_iaut_eq_bot (K : Type*) [Field K] :
    iaSubgroup K 2 = ⊥ := by
  rw [eq_bot_iff]
  intro φ hφ
  rw [Subgroup.mem_bot]
  have hM_unit : IsUnit (jacobian φ.toNonUnitalAlgHom) :=
    (lemma3_end_is_aut_iff_isUnit_jacobian φ.toNonUnitalAlgHom).mp ⟨φ, rfl⟩
  obtain ⟨uJ, huJ⟩ := hM_unit
  let M : Matrix (Fin 2) (Fin 2) (EnvelopingAssocAlg K 2) := uJ.inv
  have hMJ : M * jacobian φ.toNonUnitalAlgHom = 1 := by
    rw [← huJ]
    exact uJ.inv_mul
  have hgen0 : φ (gen K 0) = gen K 0 := by
    let f₀ : MetabelianAnticommAlg K 2 := φ (gen K 0) - gen K 0
    have hf₀ : f₀ ∈ commutatorIdeal K 2 := (mem_iaSubgroup_iff φ).mp hφ 0
    obtain ⟨w, hskew, hdiag, hderiv⟩ := lemma2_only_if hf₀
    let h₀ : EnvelopingAssocAlg K 2 := -w 0 1
    have hd0 : foxDeriv f₀ 0 = FreeAlgebra.ι K 1 * h₀ := by
      rw [hderiv 0, Fin.sum_univ_two, hdiag 0, mul_zero, zero_add, hskew 0 1]
    have hd1 : foxDeriv f₀ 1 = -(FreeAlgebra.ι K 0 * h₀) := by
      rw [hderiv 1, Fin.sum_univ_two, hdiag 1, mul_zero, add_zero]
      dsimp only [h₀]
      rw [mul_neg, neg_neg]
    have h00 := congrFun (congrFun hMJ 0) 0
    rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq] at h00
    have hj00 : jacobian φ.toNonUnitalAlgHom 0 0 = 1 + FreeAlgebra.ι K 1 * h₀ := by
      rw [jacobian_apply]
      have hφ0 : φ.toNonUnitalAlgHom (gen K 0) = gen K 0 + f₀ := by simp [f₀]
      rw [hφ0, foxDeriv_add, foxDeriv_gen, hd0]
      simp only [↓reduceIte]
    have hj10 : jacobian φ.toNonUnitalAlgHom 1 0 = -(FreeAlgebra.ι K 0 * h₀) := by
      rw [jacobian_apply]
      have hφ0 : φ.toNonUnitalAlgHom (gen K 0) = gen K 0 + f₀ := by simp [f₀]
      rw [hφ0, foxDeriv_add, foxDeriv_gen, hd1]
      simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, zero_add]
    rw [hj00, hj10] at h00
    have hh₀_zero : h₀ = 0 :=
      FreeAlgebra.eq_zero_of_unimodular_one_add_ι_mul (show (0 : Fin 2) ≠ 1 by decide) h00
    have hgrad_zero : foxGrad f₀ = 0 := by
      funext i
      fin_cases i
      · simp [hd0, hh₀_zero]
      · simp [hd1, hh₀_zero]
    have hy_zero : (umirbaevRep K 2 f₀).y = 0 :=
      (mem_commutatorIdeal_iff_y_eq_zero f₀).mp hf₀
    have hrep_zero : umirbaevRep K 2 f₀ = umirbaevRep K 2 0 :=
      SemidirectYT.ext (by simp [hy_zero]) (by simp [← foxGrad_def, hgrad_zero])
    have hf₀_zero : f₀ = 0 := lemma1_umirbaevRep_injective K 2 hrep_zero
    exact sub_eq_zero.mp hf₀_zero
  have hgen1 : φ (gen K 1) = gen K 1 := by
    let f₁ : MetabelianAnticommAlg K 2 := φ (gen K 1) - gen K 1
    have hf₁ : f₁ ∈ commutatorIdeal K 2 := (mem_iaSubgroup_iff φ).mp hφ 1
    obtain ⟨w, hskew, hdiag, hderiv⟩ := lemma2_only_if hf₁
    let h₁ : EnvelopingAssocAlg K 2 := -w 1 0
    have hd1 : foxDeriv f₁ 1 = FreeAlgebra.ι K 0 * h₁ := by
      rw [hderiv 1, Fin.sum_univ_two, hdiag 1, mul_zero, add_zero, hskew 1 0]
    have hd0 : foxDeriv f₁ 0 = -(FreeAlgebra.ι K 1 * h₁) := by
      rw [hderiv 0, Fin.sum_univ_two, hdiag 0, mul_zero, zero_add]
      dsimp only [h₁]
      rw [mul_neg, neg_neg]
    have h11 := congrFun (congrFun hMJ 1) 1
    rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq] at h11
    have hj01 : jacobian φ.toNonUnitalAlgHom 0 1 = -(FreeAlgebra.ι K 1 * h₁) := by
      rw [jacobian_apply]
      have hφ1 : φ.toNonUnitalAlgHom (gen K 1) = gen K 1 + f₁ := by simp [f₁]
      rw [hφ1, foxDeriv_add, foxDeriv_gen, hd0]
      simp only [show (0 : Fin 2) ≠ 1 by decide, ↓reduceIte, zero_add]
    have hj11 : jacobian φ.toNonUnitalAlgHom 1 1 = 1 + FreeAlgebra.ι K 0 * h₁ := by
      rw [jacobian_apply]
      have hφ1 : φ.toNonUnitalAlgHom (gen K 1) = gen K 1 + f₁ := by simp [f₁]
      rw [hφ1, foxDeriv_add, foxDeriv_gen, hd1]
      simp only [↓reduceIte]
    rw [hj01, hj11, add_comm] at h11
    have hh₁_zero : h₁ = 0 :=
      FreeAlgebra.eq_zero_of_unimodular_one_add_ι_mul (show (1 : Fin 2) ≠ 0 by decide) h11
    have hgrad_zero : foxGrad f₁ = 0 := by
      funext i
      fin_cases i
      · simp [hd0, hh₁_zero]
      · simp [hd1, hh₁_zero]
    have hy_zero : (umirbaevRep K 2 f₁).y = 0 :=
      (mem_commutatorIdeal_iff_y_eq_zero f₁).mp hf₁
    have hrep_zero : umirbaevRep K 2 f₁ = umirbaevRep K 2 0 :=
      SemidirectYT.ext (by simp [hy_zero]) (by simp [← foxGrad_def, hgrad_zero])
    have hf₁_zero : f₁ = 0 := lemma1_umirbaevRep_injective K 2 hrep_zero
    exact sub_eq_zero.mp hf₁_zero
  refine NonUnitalAlgEquiv.ext fun x ↦ ?_
  have hhom : φ.toNonUnitalAlgHom = NonUnitalAlgHom.id K (MetabelianAnticommAlg K 2) := by
    refine FreeMetabelianAnticommAlgebra.hom_ext fun j ↦ ?_
    fin_cases j
    · exact hgen0
    · exact hgen1
  exact DFunLike.congr_fun hhom x

/-- In rank $n = 2$, `linearAutHom K 2 : Aut(A) →* GL_2(K)` is injective. -/
theorem linearAutHom_rankTwo_injective (K : Type*) [Field K] :
    Function.Injective (linearAutHom K 2) := by
  rw [← MonoidHom.ker_eq_bot_iff, ker_linearAutHom_eq_iaSubgroup, lemma6_rankTwo_iaut_eq_bot]

/-- **Lemma 6**: for rank $n = 2$, $\mathrm{Aut}(A) \simeq^* GL_2(K)$. -/
@[expose] noncomputable def lemma6_rankTwo_aut_equiv_GL (K : Type*) [Field K] :
    (MetabelianAnticommAlg K 2 ≃ₙₐ[K] MetabelianAnticommAlg K 2) ≃*
      Matrix.GeneralLinearGroup (Fin 2) K :=
  MulEquiv.ofBijective (linearAutHom K 2)
    ⟨linearAutHom_rankTwo_injective K, linearAutHom_surjective K 2⟩

@[simp, grind =]
theorem lemma6_rankTwo_aut_equiv_GL_apply (K : Type*) [Field K]
    (φ : MetabelianAnticommAlg K 2 ≃ₙₐ[K] MetabelianAnticommAlg K 2) :
    lemma6_rankTwo_aut_equiv_GL K φ = linearAutHom K 2 φ := rfl

@[simp, grind =]
theorem lemma6_rankTwo_aut_equiv_GL_symm_apply (K : Type*) [Field K]
    (M : Matrix.GeneralLinearGroup (Fin 2) K) :
    (lemma6_rankTwo_aut_equiv_GL K).symm M = glToAut K 2 M :=
  (lemma6_rankTwo_aut_equiv_GL K).injective (by simp [linearAutHom_comp_glToAut])

/-- In rank $n = 1$, $\mathrm{Aut}(A) \simeq^* GL_1(K)$ (Section 5, p. 7). -/
noncomputable def rankOne_aut_equiv_GL (K : Type*) [Field K] :
    (MetabelianAnticommAlg K 1 ≃ₙₐ[K] MetabelianAnticommAlg K 1) ≃*
      Matrix.GeneralLinearGroup (Fin 1) K := by
  refine MulEquiv.ofBijective (linearAutHom K 1) ⟨?_, linearAutHom_surjective K 1⟩
  rw [← MonoidHom.ker_eq_bot_iff, ker_linearAutHom_eq_iaSubgroup, eq_bot_iff]
  intro φ hφ
  rw [Subgroup.mem_bot]
  have hf₀ : φ (gen K 0) - gen K 0 ∈ commutatorIdeal K 1 := (mem_iaSubgroup_iff φ).mp hφ 0
  have hrep : umirbaevRep K 1 (φ (gen K 0) - gen K 0) = umirbaevRep K 1 0 := by
    refine SemidirectYT.ext ((mem_commutatorIdeal_iff_y_eq_zero _).mp hf₀) (funext fun i ↦ ?_)
    fin_cases i
    obtain ⟨w, _, hdiag, hderiv⟩ := lemma2_only_if hf₀
    change foxDeriv (φ (gen K 0) - gen K 0) 0 = 0
    rw [hderiv 0, Fin.sum_univ_one, hdiag 0, mul_zero]
  have hgen0 : φ (gen K 0) = gen K 0 :=
    sub_eq_zero.mp (lemma1_umirbaevRep_injective K 1 hrep)
  refine NonUnitalAlgEquiv.ext fun x ↦ ?_
  have hhom : φ.toNonUnitalAlgHom = NonUnitalAlgHom.id K (MetabelianAnticommAlg K 1) := by
    refine FreeMetabelianAnticommAlgebra.hom_ext fun j ↦ ?_
    fin_cases j
    exact hgen0
  exact DFunLike.congr_fun hhom x

private def glOneEquivUnits (K : Type*) [Field K] :
    Matrix.GeneralLinearGroup (Fin 1) K ≃* Kˣ where
  toFun M :=
    { val := M.val 0 0, inv := M.inv 0 0
      val_inv := by simpa [Matrix.mul_apply,
        Fin.sum_univ_one] using congrFun (congrFun M.val_inv 0) 0
      inv_val := by simpa [Matrix.mul_apply,
        Fin.sum_univ_one] using congrFun (congrFun M.inv_val 0) 0 }
  invFun u :=
    { val := Matrix.of fun _ _ ↦ u.1, inv := Matrix.of fun _ _ ↦ u⁻¹.1
      val_inv := by ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply]
      inv_val := by ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply] }
  left_inv M := by refine Units.ext (Matrix.ext fun i j ↦ ?_); fin_cases i; fin_cases j; rfl
  right_inv _ := Units.ext rfl
  map_mul' _ _ := Units.ext (by simp [Matrix.mul_apply])

/-- In rank $n = 1$, $\mathrm{Aut}(A) \simeq^* K^\times$ (`Section 5, p. 7`). -/
noncomputable def rankOne_aut_equiv_units (K : Type*) [Field K] :
    (MetabelianAnticommAlg K 1 ≃ₙₐ[K] MetabelianAnticommAlg K 1) ≃* Kˣ :=
  (rankOne_aut_equiv_GL K).trans (glOneEquivUnits K)

private def swapMat2 {K : Type*} [Zero K] [One K] : Matrix (Fin 2) (Fin 2) K :=
  fun i j ↦ if i = 0 then (if j = 0 then 0 else 1) else (if j = 0 then 1 else 0)

/-- Non-vacuity witness for rank $n = 2$: `MetabelianAnticommAlg K 2` is non-commutative
(`gen K 1 * gen K 0 ≠ 0`) and admits a nontrivial automorphism mapped to a nontrivial element of
$GL_2(K)$ under `lemma6_rankTwo_aut_equiv_GL`. -/
theorem rankTwo_aut_nonvacuous_witness (K : Type*) [Field K] :
    gen K (1 : Fin 2) * gen K (0 : Fin 2) ≠ 0 ∧
      ∃ φ : MetabelianAnticommAlg K 2 ≃ₙₐ[K] MetabelianAnticommAlg K 2,
        φ ≠ 1 ∧ lemma6_rankTwo_aut_equiv_GL K φ ≠ 1 := by
  have hnoncomm : gen K (1 : Fin 2) * gen K (0 : Fin 2) ≠ 0 :=
    gen_mul_gen_ne_zero K (by decide : (1 : Fin 2) ≠ 0)
  let M : Matrix.GeneralLinearGroup (Fin 2) K :=
    { val := swapMat2
      inv := swapMat2
      val_inv := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [swapMat2, Matrix.mul_apply, Fin.sum_univ_two]
      inv_val := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [swapMat2, Matrix.mul_apply, Fin.sum_univ_two] }
  have hM_ne : M ≠ 1 := by
    intro h1
    have hval : M.val = (1 : Matrix (Fin 2) (Fin 2) K) := Units.ext_iff.mp h1
    have h00 : M.val 0 0 = (1 : Matrix (Fin 2) (Fin 2) K) 0 0 := congrFun (congrFun hval 0) 0
    simp [M, swapMat2] at h00
  let φ := glToAut K 2 M
  have hgl_eq : lemma6_rankTwo_aut_equiv_GL K φ = M :=
    linearAutHom_comp_glToAut K 2 M
  have hgl_ne : lemma6_rankTwo_aut_equiv_GL K φ ≠ 1 := by
    rw [hgl_eq]
    exact hM_ne
  have hφ_ne : φ ≠ 1 := by
    intro h1
    apply hgl_ne
    rw [h1, map_one]
  exact ⟨hnoncomm, φ, hφ_ne, hgl_ne⟩

end RankTwo

end Papers.arxiv_2512_11688

end
