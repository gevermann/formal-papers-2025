module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdenacer Makhlouf, Andrés
   Pérez-Rodríguez, "On formal deformations and degenerations of evolution algebras",
   arXiv:2512.07002, https://arxiv.org/abs/2512.07002v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_07002.Defs
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Formal Deformations, Non-Rigidity, and Second Cohomology of Evolution Algebras

Formalization of Sections 3 and 4.0 of Makhlouf and Pérez-Rodríguez (`arXiv:2512.07002v1`) under
standard Lean axioms:
- **Example 3.3** (ll. 296–306): `markovPowerSeriesMatrix`, `markovFormalDeformation`,
  `isEvolutionAlgebra_markovDeformedAlgebra`.
- **Proposition 3.8, Theorem 3.9, Corollary 3.11, Remark 3.12, Lemma 3.13** (ll. 342–447):
  `exists_matrix_of_deformationEquiv`, `exists_endomorphism_of_deformationEquiv`,
  `exists_endomorphism_of_isTrivialDeformation`, `charTwo_deformationEquiv_cond`,
  `mem_derivationLieAlgebra_iff_repr_charTwo`, `sum_smul_mulSeries_applySeries_eq_zero`.
- **1D regular counterexample & sharp Theorem 3.14 / Corollary 3.15** (ll. 448–496):
  On the $1$-dimensional regular evolution algebra `OfMatrix (1 : Matrix (Fin 1) (Fin 1) K)`
  (`isEvolutionAlgebra_ofMatrix_one_fin1`, `isPerfect_ofMatrix_one_fin1`), every formal or
  infinitesimal deformation is trivial and $\mathcal{H}^2 = 0$
  (`isTrivialDeformation_ofMatrix_one_fin1`, `isTrivialInfDef_ofMatrix_one_fin1`,
  `subsingleton_secondCohomology_ofMatrix_one_fin1`, `not_forall_firstOrder_nontrivial`,
  `not_forall_infDef_nontrivial`; Case 1 at l. 466 picks $k \ne i$, needing $\dim_K V \ge 2$).
  Non-rigidity holds iff `¬(Fintype.card ι = 1 ∧ NonAssocAlgebra.IsPerfect K A)`
  (`exists_firstOrder_nontrivial_iff`, `exists_order_one_nontrivial_iff`,
  `exists_order_one_nontrivial_of_two_le_card`, `exists_order_one_nontrivial_of_not_isPerfect`,
  `exists_nontrivial_infDef_iff`).
- **Corollaries 4.2, 4.3, 4.4** (ll. 508–518):
  `mkSecondCohomology_infinitesimal_eq_of_deformationEquiv`, `infDefQuotEquivSecondCohomology`,
  `nontrivial_secondCohomology_iff`, `not_forall_secondCohomology_nontrivial`. -/

public section

namespace Papers.arxiv_2512_07002

open EvolutionAlgebra

/-! ### 1. Markov-chain formal evolution deformation over $\mathbb{R}[[t]]$ -/

/-- Formal series $\sum_{n \ge 0} (-1)^n (\frac{3}{2} A)^n t^n / n!$ in $\mathbb{R}[[t]]$. -/
noncomputable def markovExpSeries (A : ℝ) : PowerSeries ℝ :=
  PowerSeries.mk fun n ↦ (-1 : ℝ) ^ n * (3 / 2 * A) ^ n / (n.factorial : ℝ)

/-- Formal series $\sum_{n \ge 0} (-1)^n \alpha^{2n} t^{2n} / (2n)!$ in $\mathbb{R}[[t]]$. -/
noncomputable def markovCosSeries (α : ℝ) : PowerSeries ℝ :=
  PowerSeries.mk fun m ↦ if Even m then (-1 : ℝ) ^ (m / 2) * α ^ m / (m.factorial : ℝ) else 0

/-- Formal series $\sum_{n \ge 0} (-1)^n \alpha^{2n+1} t^{2n+1} / (2n+1)!$ in $\mathbb{R}[[t]]$. -/
noncomputable def markovSinSeries (α : ℝ) : PowerSeries ℝ :=
  PowerSeries.mk fun m ↦ if Odd m then (-1 : ℝ) ^ (m / 2) * α ^ m / (m.factorial : ℝ) else 0

@[simp] theorem coeff_zero_markovExpSeries (A : ℝ) :
    PowerSeries.coeff 0 (markovExpSeries A) = 1 := by simp [markovExpSeries]
@[simp] theorem coeff_zero_markovCosSeries (α : ℝ) :
    PowerSeries.coeff 0 (markovCosSeries α) = 1 := by simp [markovCosSeries]
@[simp] theorem coeff_zero_markovSinSeries (α : ℝ) :
    PowerSeries.coeff 0 (markovSinSeries α) = 0 := by simp [markovSinSeries]

/-- Diagonal formal power series entry $\omega_{ii}^{[t]}$ with $\alpha = \frac{\sqrt{3}}{2} A$. -/
noncomputable def markovDiagEntry (A : ℝ) : PowerSeries ℝ :=
  PowerSeries.C (2 / 3 : ℝ) * markovExpSeries A * markovCosSeries (Real.sqrt 3 / 2 * A) +
    PowerSeries.C (1 / 3 : ℝ)

/-- Cyclic off-diagonal entry $\omega_{12}^{[t]} = \omega_{23}^{[t]} = \omega_{31}^{[t]}$. -/
noncomputable def markovCycEntry (A : ℝ) : PowerSeries ℝ :=
  markovExpSeries A * (PowerSeries.C (1 / Real.sqrt 3) * markovSinSeries (Real.sqrt 3 / 2 * A) -
    PowerSeries.C (1 / 3 : ℝ) * markovCosSeries (Real.sqrt 3 / 2 * A)) + PowerSeries.C (1 / 3 : ℝ)

/-- Anti-cyclic entry $\omega_{21}^{[t]} = \omega_{32}^{[t]} = \omega_{13}^{[t]}$. -/
noncomputable def markovAntiCycEntry (A : ℝ) : PowerSeries ℝ :=
  -(markovExpSeries A * (PowerSeries.C (1 / Real.sqrt 3) * markovSinSeries (Real.sqrt 3 / 2 * A) +
    PowerSeries.C (1 / 3 : ℝ) * markovCosSeries (Real.sqrt 3 / 2 * A))) + PowerSeries.C (1 / 3 : ℝ)

@[simp] theorem coeff_zero_markovDiagEntry (A : ℝ) :
    PowerSeries.coeff 0 (markovDiagEntry A) = 1 := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff]
  simp [markovDiagEntry, markovExpSeries, markovCosSeries]; norm_num
@[simp] theorem coeff_zero_markovCycEntry (A : ℝ) :
    PowerSeries.coeff 0 (markovCycEntry A) = 0 := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff]
  simp [markovCycEntry, markovExpSeries, markovSinSeries, markovCosSeries]
@[simp] theorem coeff_zero_markovAntiCycEntry (A : ℝ) :
    PowerSeries.coeff 0 (markovAntiCycEntry A) = 0 := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff]
  simp [markovAntiCycEntry, markovExpSeries, markovSinSeries, markovCosSeries]

/-- The $3 \times 3$ Markov formal power series structure matrix over $\mathbb{R}[[t]]$. -/
noncomputable def markovPowerSeriesMatrix (A : ℝ) : Matrix (Fin 3) (Fin 3) (PowerSeries ℝ) :=
  Matrix.of fun i j ↦ if i = j then markovDiagEntry A
    else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then markovCycEntry A
    else markovAntiCycEntry A

@[simp] theorem markovPowerSeriesMatrix_apply (A : ℝ) (i j : Fin 3) :
    markovPowerSeriesMatrix A i j = if i = j then markovDiagEntry A
      else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then markovCycEntry A
      else markovAntiCycEntry A := by simp [markovPowerSeriesMatrix]

/-- Specializing `markovPowerSeriesMatrix A` at $t = 0$ yields the $3 \times 3$ identity matrix. -/
theorem coeff_zero_markovPowerSeriesMatrix (A : ℝ) (i j : Fin 3) :
    PowerSeries.coeff 0 (markovPowerSeriesMatrix A i j) = (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := by
  fin_cases i <;> fin_cases j <;> simp

/-- Formal Markov evolution deformation of `OfMatrix (1 : Matrix (Fin 3) (Fin 3) ℝ)`. -/
noncomputable def markovFormalDeformation (A : ℝ) :
    FormalDeformation (stdBasis (1 : Matrix (Fin 3) (Fin 3) ℝ)) where
  term k := ((cocycleMatrixEquiv (stdBasis (1 : Matrix (Fin 3) (Fin 3) ℝ))).symm
    (Matrix.of fun i j ↦ PowerSeries.coeff k (markovPowerSeriesMatrix A i j))).1
  term_zero := by
    let b := stdBasis (1 : Matrix (Fin 3) (Fin 3) ℝ)
    refine cocycle_ext_basis ((cocycleMatrixEquiv b).symm _).2
      (mem_cocycleSubmodule_iff.mpr (isNaturalBasis_stdBasis _)) fun i ↦ ?_
    rw [cocycleMatrixEquiv_symm_apply_same, LinearMap.mul_apply', mul_self_eq_sum_structureMatrix b]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [Matrix.of_apply, coeff_zero_markovPowerSeriesMatrix, structureMatrix_stdBasis]
  natural i j hij := by
    ext k
    rw [FormalSeriesModule.coeff_formalBracket_inl, FormalSeriesModule.coeff_zero]
    exact cocycleMatrixEquiv_symm_apply_ne _ _ hij

theorem structureCoeff_markovFormalDeformation (A : ℝ) (k : ℕ) (i j : Fin 3) :
    (markovFormalDeformation A).structureCoeff k i j =
      PowerSeries.coeff k (markovPowerSeriesMatrix A i j) := by
  let b := stdBasis (1 : Matrix (Fin 3) (Fin 3) ℝ)
  let M := Matrix.of fun p q ↦ PowerSeries.coeff k (markovPowerSeriesMatrix A p q)
  rw [FormalDeformation.structureCoeff_apply]
  exact (cocycleMatrixEquiv_apply b ((cocycleMatrixEquiv b).symm M) i j).symm.trans
    (by rw [LinearEquiv.apply_symm_apply]; rfl)

/-- Basis squares in `markovFormalDeformation A` expand along `markovPowerSeriesMatrix A`. -/
theorem mulSeries_basis_markovFormalDeformation (A : ℝ) (i : Fin 3) :
    (markovFormalDeformation A).mulSeries
        (FormalSeriesModule.inl (R := ℝ) (stdBasis (1 : Matrix (Fin 3) (Fin 3) ℝ) i))
        (FormalSeriesModule.inl (R := ℝ) (stdBasis (1 : Matrix (Fin 3) (Fin 3) ℝ) i)) =
      ∑ j : Fin 3, markovPowerSeriesMatrix A i j •
        FormalSeriesModule.inl (R := ℝ) (stdBasis (1 : Matrix (Fin 3) (Fin 3) ℝ) j) := by
  ext k; rw [FormalDeformation.mulSeries_inl_coeff, FormalSeriesModule.coeff_sum]
  change ((cocycleMatrixEquiv (stdBasis (1 : Matrix (Fin 3) (Fin 3) ℝ))).symm
    (Matrix.of fun p q ↦ PowerSeries.coeff k (markovPowerSeriesMatrix A p q))).1
      (stdBasis _ i) (stdBasis _ i) = _
  rw [cocycleMatrixEquiv_symm_apply_same]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [FormalSeriesModule.coeff_smul_inl, Matrix.of_apply]

/-- `DeformedAlgebra (markovFormalDeformation A)` is an evolution $\mathbb{R}[[t]]$-algebra. -/
theorem isEvolutionAlgebra_markovDeformedAlgebra (A : ℝ) :
    IsEvolutionAlgebra (PowerSeries ℝ) (DeformedAlgebra (markovFormalDeformation A)) :=
  isEvolutionAlgebra_deformedAlgebra (markovFormalDeformation A)

/-! ### 2. Equivalence conditions, infinitesimal differences, and linear dependencies -/

section FormalSeriesModSq
variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

private theorem X_pow_smul_coeff (n m : ℕ) (U : FormalSeriesModule R A) :
    ((PowerSeries.X ^ n : PowerSeries R) • U).coeff m = if n ≤ m then U.coeff (m - n) else 0 := by
  rw [FormalSeriesModule.coeff_smul]; split_ifs with hnm
  · refine Finset.sum_eq_single (n, m - n) ?_ ?_ |>.trans (by simp [PowerSeries.coeff_X_pow])
    · rintro ⟨p, q⟩ hpq hne
      have hp : p ≠ n := fun h ↦ hne (by
        have := Finset.HasAntidiagonal.mem_antidiagonal.mp hpq; ext <;> omega)
      simp [PowerSeries.coeff_X_pow, hp]
    · exact fun h ↦ (h (Finset.HasAntidiagonal.mem_antidiagonal.mpr (by omega))).elim
  · refine Finset.sum_eq_zero fun ⟨p, q⟩ hpq ↦ ?_
    have hp : p ≠ n := by have := Finset.HasAntidiagonal.mem_antidiagonal.mp hpq; omega
    simp [PowerSeries.coeff_X_pow, hp]

private theorem X_smul_coeff (m : ℕ) (U : FormalSeriesModule R A) :
    ((PowerSeries.X : PowerSeries R) • U).coeff m = if 1 ≤ m then U.coeff (m - 1) else 0 := by
  simpa using X_pow_smul_coeff 1 m U

private theorem formalSeries_decomp_one (U : FormalSeriesModule R A) :
    U = FormalSeriesModule.inl (R := R) (U.coeff 0) +
      (PowerSeries.X : PowerSeries R) • ⟨(U.coeff <| · + 1)⟩ := by
  ext m; rcases m with _ | k <;> simp only [FormalSeriesModule.coeff_add,
    FormalSeriesModule.coeff_inl, X_smul_coeff, Nat.le_add_left, Nat.add_sub_cancel,
    show ¬(1 ≤ 0) by omega, ↓reduceIte, add_zero, zero_add, Nat.succ_ne_zero]

private theorem applySeries_coeff_zero (φ : FormalIso R A) (U : FormalSeriesModule R A) :
    (φ.applySeries U).coeff 0 = U.coeff 0 := by
  conv_lhs => rw [formalSeries_decomp_one U]
  simp only [map_add, map_smul, FormalSeriesModule.coeff_add, FormalIso.applySeries_inl_coeff,
    X_smul_coeff, show ¬(1 ≤ 0) by omega, ↓reduceIte, φ.term_zero, LinearMap.id_apply, add_zero]

private theorem applySeries_coeff_one (φ : FormalIso R A) (U : FormalSeriesModule R A) :
    (φ.applySeries U).coeff 1 = φ.term 1 (U.coeff 0) + U.coeff 1 := by
  let U' : FormalSeriesModule R A := ⟨(U.coeff <| · + 1)⟩
  conv_lhs => rw [show U = FormalSeriesModule.inl (R := R) (U.coeff 0) +
    (PowerSeries.X : PowerSeries R) • U' from formalSeries_decomp_one U]
  simp only [map_add, map_smul, FormalSeriesModule.coeff_add, FormalIso.applySeries_inl_coeff,
    X_smul_coeff, Nat.le_refl, Nat.sub_self, ↓reduceIte, applySeries_coeff_zero]; rfl
end FormalSeriesModSq

section EquivalenceAndInfinitesimals
variable {ι R A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A] {b : Module.Basis ι R A}

private theorem mulSeries_coeff_zero (lam : FormalDeformation b) (U V : FormalSeriesModule R A) :
    (lam.mulSeries U V).coeff 0 = U.coeff 0 * V.coeff 0 := by
  conv_lhs => rw [formalSeries_decomp_one U, formalSeries_decomp_one V]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_add, smul_smul,
    ← sq, FormalSeriesModule.coeff_add, FormalDeformation.mulSeries_inl_coeff,
    FormalDeformation.term_zero_apply, X_smul_coeff, X_pow_smul_coeff, show ¬(1 ≤ 0) by omega,
    show ¬(2 ≤ 0) by omega, ↓reduceIte, add_zero]

private theorem mulSeries_coeff_one (lam : FormalDeformation b) (U V : FormalSeriesModule R A) :
    (lam.mulSeries U V).coeff 1 = lam.infinitesimal (U.coeff 0) (V.coeff 0) +
      U.coeff 0 * V.coeff 1 + U.coeff 1 * V.coeff 0 := by
  let U' : FormalSeriesModule R A := ⟨(U.coeff <| · + 1)⟩
  let V' : FormalSeriesModule R A := ⟨(V.coeff <| · + 1)⟩
  conv_lhs => rw [show U = FormalSeriesModule.inl (R := R) (U.coeff 0) +
      (PowerSeries.X : PowerSeries R) • U' from formalSeries_decomp_one U,
    show V = FormalSeriesModule.inl (R := R) (V.coeff 0) +
      (PowerSeries.X : PowerSeries R) • V' from formalSeries_decomp_one V]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_add, smul_smul,
    ← sq, FormalSeriesModule.coeff_add, FormalDeformation.mulSeries_inl_coeff, X_smul_coeff,
    X_pow_smul_coeff, Nat.le_refl, Nat.sub_self, show ¬(2 ≤ 1) by omega, ↓reduceIte,
    mulSeries_coeff_zero, FormalSeriesModule.coeff_inl, FormalDeformation.infinitesimal_apply,
    add_zero]; change _ = _ + U.coeff 0 * V'.coeff 0 + U'.coeff 0 * V.coeff 0; abel

private theorem coboundaryMap_basis_ne (hb : IsNaturalBasis b) (φ : Module.End R A) {i j : ι}
    (hij : i ≠ j) : coboundaryMap R A φ (b i) (b j) =
      -(b.repr (φ (b j)) i • (b i * b i) + b.repr (φ (b i)) j • (b j * b j)) := by
  have hm : b i * φ (b j) = b.repr (φ (b j)) i • (b i * b i) := by
    rw [hb.comm (b i) (φ (b j))]; exact hb.mul_basis_eq_smul_mul_self (φ (b j)) i
  rw [coboundaryMap_apply, hb i j hij, map_zero, hm, hb.mul_basis_eq_smul_mul_self (φ (b i)) j]
  abel

private theorem coboundaryMap_basis_self (hb : IsNaturalBasis b) (φ : Module.End R A) (i : ι) :
    coboundaryMap R A φ (b i) (b i) = φ (b i * b i) - (2 * b.repr (φ (b i)) i) • (b i * b i) := by
  have hm : b i * φ (b i) = b.repr (φ (b i)) i • (b i * b i) := by
    rw [hb.comm (b i) (φ (b i))]; exact hb.mul_basis_eq_smul_mul_self (φ (b i)) i
  rw [coboundaryMap_apply, hm, hb.mul_basis_eq_smul_mul_self (φ (b i)) i, two_mul, add_smul]; abel

/-- Along $\nu_t \cong_{\phi_t} \lambda_t$, $\lambda_1 - \nu_1$ is the coboundary of $\phi_1$. -/
theorem DeformationEquivVia.infinitesimal_sub_eq [Finite ι] {ν lam : FormalDeformation b}
    {φ : FormalIso R A} (h : DeformationEquivVia ν lam φ) (u v : A) :
    lam.infinitesimal u v - ν.infinitesimal u v =
      φ.term 1 (u * v) - u * φ.term 1 v - φ.term 1 u * v := by
  have h1 := congrArg (fun s : FormalSeriesModule R A ↦ s.coeff 1)
    (h.applySeries_mulSeries (FormalSeriesModule.inl (R := R) u)
      (FormalSeriesModule.inl (R := R) v))
  simp only [applySeries_coeff_one, mulSeries_coeff_one, FormalDeformation.mulSeries_inl_coeff,
    FormalDeformation.term_zero_apply, FormalIso.applySeries_inl_coeff, φ.term_zero,
    LinearMap.id_apply, FormalDeformation.infinitesimal_apply] at h1
  rw [FormalDeformation.infinitesimal_apply, FormalDeformation.infinitesimal_apply]
  calc lam.term 1 u v - ν.term 1 u v
      = (lam.term 1 u v + u * φ.term 1 v + φ.term 1 u * v) -
          u * φ.term 1 v - φ.term 1 u * v - ν.term 1 u v := by abel
    _ = (φ.term 1 (u * v) + ν.term 1 u v) -
          u * φ.term 1 v - φ.term 1 u * v - ν.term 1 u v := by rw [← h1]
    _ = φ.term 1 (u * v) - u * φ.term 1 v - φ.term 1 u * v := by abel

/-- Operator-level coboundary identity $\delta_\mu(\phi_1) = \lambda_1 - \nu_1$. -/
theorem DeformationEquivVia.coboundaryMap_term_one [Finite ι] {ν lam : FormalDeformation b}
    {φ : FormalIso R A} (h : DeformationEquivVia ν lam φ) :
    coboundaryMap R A (φ.term 1) = lam.infinitesimal - ν.infinitesimal := by
  ext u v; simp only [coboundaryMap_apply, LinearMap.sub_apply]
  exact (h.infinitesimal_sub_eq u v).symm

/-- Equivalent formal deformations admit a matrix $\xi \in M_\iota(R)$ satisfying the off-diagonal
and first-order structure-constant compatibility relations. -/
theorem exists_matrix_of_deformationEquiv [Fintype ι] (hb : IsNaturalBasis b)
    {ν lam : FormalDeformation b} (h : DeformationEquiv ν lam) : ∃ ξ : Matrix ι ι R,
      (∀ i j : ι, i ≠ j → ∀ k : ι,
        ξ j i * structureMatrix b j k + ξ i j * structureMatrix b i k = 0) ∧
      (∀ i k : ι, ν.structureCoeff 1 i k + ∑ p : ι, structureMatrix b i p * ξ k p =
        lam.structureCoeff 1 i k + 2 * ξ i i * structureMatrix b i k) := by
  obtain ⟨φ, hφ⟩ := (deformationEquiv_iff ν lam).mp h
  refine ⟨Matrix.of fun p q ↦ b.repr (φ.term 1 (b q)) p, fun i j hij k ↦ ?_, fun i k ↦ ?_⟩
  · have h0 := DFunLike.congr_fun (DFunLike.congr_fun hφ.coboundaryMap_term_one (b i)) (b j)
    rw [coboundaryMap_basis_ne hb (φ.term 1) hij, LinearMap.sub_apply, LinearMap.sub_apply,
      FormalDeformation.infinitesimal_apply, FormalDeformation.infinitesimal_apply,
      mem_cocycleSubmodule_iff.mp (ν.term_mem_cocycleSubmodule 1) i j hij,
      mem_cocycleSubmodule_iff.mp (lam.term_mem_cocycleSubmodule 1) i j hij, sub_zero,
      neg_eq_zero] at h0
    simpa [Matrix.of_apply, ← structureMatrix_apply, add_comm] using congrArg (b.repr · k) h0
  · have hii := DFunLike.congr_fun (DFunLike.congr_fun hφ.coboundaryMap_term_one (b i)) (b i)
    rw [coboundaryMap_basis_self hb (φ.term 1) i] at hii
    have hφsq : b.repr (φ.term 1 (b i * b i)) k =
        ∑ p : ι, structureMatrix b i p * b.repr (φ.term 1 (b p)) k := by
      rw [mul_self_eq_sum_structureMatrix b i, map_sum, map_sum]
      change Finsupp.applyAddHom k (∑ p : ι, b.repr (φ.term 1 (structureMatrix b i p • b p))) = _
      rw [map_sum]; exact Finset.sum_congr rfl fun p _ ↦ by simp [map_smul, smul_eq_mul]
    have hk := congrArg (fun z ↦ b.repr z k) hii
    simp only [LinearMap.sub_apply, FormalDeformation.infinitesimal_apply, map_sub,
      Finsupp.sub_apply, hφsq, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
      ← FormalDeformation.structureCoeff_apply, ← structureMatrix_apply] at hk
    simp only [Matrix.of_apply]; linear_combination hk

/-- Equivalent formal evolution deformations have coboundary-equivalent infinitesimals. -/
theorem exists_endomorphism_of_deformationEquiv [Finite ι] {ν lam : FormalDeformation b}
    (h : DeformationEquiv ν lam) : ∃ φ : Module.End R A, ∀ u v : A,
      lam.infinitesimal u v - ν.infinitesimal u v = φ (u * v) - u * φ v - φ u * v := by
  obtain ⟨φ, hφ⟩ := (deformationEquiv_iff ν lam).mp h; exact ⟨φ.term 1, hφ.infinitesimal_sub_eq⟩

/-- Every trivial formal evolution deformation has coboundary infinitesimal. -/
theorem exists_endomorphism_of_isTrivialDeformation [Finite ι] (hb : IsNaturalBasis b)
    {ν : FormalDeformation b} (h : IsTrivialDeformation b hb ν) : ∃ φ : Module.End R A, ∀ u v : A,
      ν.infinitesimal u v = φ (u * v) - u * φ v - φ u * v := by
  obtain ⟨ψ, hψ⟩ := exists_endomorphism_of_deformationEquiv ((isTrivialDeformation_iff b hb ν).mp h)
  refine ⟨-ψ, fun u v ↦ ?_⟩; have huv := hψ u v
  simp only [FormalDeformation.undeformed_infinitesimal, LinearMap.zero_apply, zero_sub] at huv
  simp only [LinearMap.neg_apply, mul_neg, neg_mul]
  exact (neg_neg _).symm.trans ((congrArg Neg.neg huv).trans (by abel))

/-- The infinitesimal 2-cocycle of any trivial formal deformation lies in $\mathcal{B}^2$. -/
theorem infinitesimalCocycle_mem_coboundary_of_isTrivialDeformation [Finite ι]
    (hb : IsNaturalBasis b) {ν : FormalDeformation b} (h : IsTrivialDeformation b hb ν) :
    ν.infinitesimalCocycle ∈ coboundarySubmodule b := by
  obtain ⟨φ, hφ⟩ := exists_endomorphism_of_isTrivialDeformation hb h
  refine mem_coboundarySubmodule_iff.mpr ⟨φ, LinearMap.ext fun u ↦ LinearMap.ext fun v ↦ ?_⟩
  simp only [coboundaryMap_apply, FormalDeformation.coe_infinitesimalCocycle]; exact (hφ u v).symm

/-- Simplified first-order equivalence relations in characteristic two (`2 * ξ i i * ω i k = 0`). -/
theorem charTwo_deformationEquiv_cond [Fintype ι] [CharP R 2] (hb : IsNaturalBasis b)
    {ν lam : FormalDeformation b} (h : DeformationEquiv ν lam) : ∃ ξ : Matrix ι ι R,
      (∀ i j : ι, i ≠ j → ∀ k : ι,
        ξ j i * structureMatrix b j k + ξ i j * structureMatrix b i k = 0) ∧
      (∀ i k : ι, ν.structureCoeff 1 i k + ∑ p : ι, structureMatrix b i p * ξ k p =
        lam.structureCoeff 1 i k) := by
  have htwo : (2 : R) = 0 := by simpa using (CharP.cast_eq_zero R 2)
  obtain ⟨ξ, h1, h2⟩ := exists_matrix_of_deformationEquiv hb h
  exact ⟨ξ, h1, fun i k ↦ by have hik := h2 i k; rwa [htwo, zero_mul, zero_mul, add_zero] at hik⟩

/-- Coordinate characterization of derivations of an evolution algebra in characteristic two. -/
theorem mem_derivationLieAlgebra_iff_repr_charTwo [Fintype ι] [CharP R 2]
    (b : Module.Basis ι R A) (hb : IsNaturalBasis b) (D : Module.End R A) :
    D ∈ TauCeti.derivationLieAlgebra R A ↔ (∀ i j k : ι, i ≠ j →
        b.repr (D (b j)) i * structureMatrix b i k +
          b.repr (D (b i)) j * structureMatrix b j k = 0) ∧
      (∀ i k : ι, ∑ p : ι, structureMatrix b i p * b.repr (D (b p)) k = 0) := by
  have htwo : (2 : R) = 0 := by simpa using (CharP.cast_eq_zero R 2)
  rw [mem_derivationLieAlgebra_iff_repr b hb D]; simp [htwo]

/-- Scalar linear relations among deformed squares $\nu_t(b_i, b_i)$ transport along $\phi_t$. -/
theorem sum_smul_mulSeries_applySeries_eq_zero [Fintype ι]
    {ν lam : FormalDeformation b} {φ : FormalIso R A} (hφ : DeformationEquivVia ν lam φ)
    (α : ι → R) (hsum : ∑ i : ι, PowerSeries.C (α i) •
      ν.mulSeries (FormalSeriesModule.inl (R := R) (b i))
        (FormalSeriesModule.inl (R := R) (b i)) = 0) :
    ∑ i : ι, PowerSeries.C (α i) • lam.mulSeries
      (φ.applySeries (FormalSeriesModule.inl (R := R) (b i)))
      (φ.applySeries (FormalSeriesModule.inl (R := R) (b i))) = 0 := by
  have h0 := congrArg φ.applySeries hsum; rw [map_sum, map_zero] at h0
  simpa only [map_smul, (deformationEquivVia_iff_basis ν lam φ).mp hφ] using h0
end EquivalenceAndInfinitesimals

/-! ### 3. 1D regular rigidity counterexample and sharp non-rigidity classification -/

section NonRigidityAndCounterexample
variable {ι K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]

omit [IsScalarTower K A A] [SMulCommClass K A A] in
private theorem repr_smul_single_card_one [Fintype ι] (b : Module.Basis ι K A)
    (hcard : Fintype.card ι = 1) (i₀ : ι) (x : A) : x = b.repr x i₀ • b i₀ := by
  conv_lhs => rw [← b.sum_repr x]
  exact Finset.sum_eq_single i₀
    (fun j _ hji ↦ (hji (Fintype.card_le_one_iff.mp hcard.le j i₀)).elim)
    fun hi ↦ (hi (Finset.mem_univ i₀)).elim

private theorem structureMatrix_entry_ne_zero_of_card_one_isPerfect [Fintype ι]
    {b : Module.Basis ι K A} (hb : IsNaturalBasis b) (hcard : Fintype.card ι = 1)
    (hperf : NonAssocAlgebra.IsPerfect K A) (i₀ : ι) : structureMatrix b i₀ i₀ ≠ 0 := by
  classical
  have hdet := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp
    ((isPerfect_iff_isUnit_structureMatrix b hb).mp hperf))
  exact fun hzero ↦ hdet (Matrix.det_eq_zero_of_row_eq_zero i₀ fun j ↦
    (Fintype.card_le_one_iff.mp hcard.le j i₀) ▸ hzero)

/-- Every 2-cocycle of a $1$-dimensional perfect evolution algebra over a field is a coboundary. -/
theorem coboundarySubmodule_eq_top_of_card_one_isPerfect [Fintype ι]
    (b : Module.Basis ι K A) (hb : IsNaturalBasis b) (hcard : Fintype.card ι = 1)
    (hperf : NonAssocAlgebra.IsPerfect K A) : coboundarySubmodule b = ⊤ := by
  obtain ⟨i₀⟩ : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have huniq : ∀ j : ι, j = i₀ := fun j ↦ Fintype.card_le_one_iff.mp hcard.le j i₀
  have hω := structureMatrix_entry_ne_zero_of_card_one_isPerfect hb hcard hperf i₀
  refine eq_top_iff.mpr fun θ _ ↦ mem_coboundarySubmodule_iff.mpr ?_
  let c : K := b.repr (θ.1 (b i₀) (b i₀)) i₀
  refine ⟨(-c * (structureMatrix b i₀ i₀)⁻¹) • LinearMap.id,
    cocycle_ext_basis (mem_cocycleSubmodule_iff.mpr fun i j hij ↦
      (hij ((huniq i).trans (huniq j).symm)).elim) θ.2 fun i ↦ ?_⟩
  rw [huniq i, coboundaryMap_basis_self hb _ i₀]
  simp only [LinearMap.smul_apply, LinearMap.id_apply, map_smul, b.repr_self,
    Finsupp.smul_single_one, Finsupp.single_eq_same]
  rw [repr_smul_single_card_one b hcard i₀ (b i₀ * b i₀),
    repr_smul_single_card_one b hcard i₀ (θ.1 (b i₀) (b i₀)), smul_smul, smul_smul, ← sub_smul,
    ← structureMatrix_apply b i₀ i₀]; congr 1; field_simp [hω]; ring

/-- $\mathcal{H}^2(\mathcal{E}) = 0$ (`Subsingleton`) for any 1D perfect evolution algebra. -/
theorem subsingleton_secondCohomology_of_card_one_isPerfect [Fintype ι]
    (b : Module.Basis ι K A) (hb : IsNaturalBasis b) (hcard : Fintype.card ι = 1)
    (hperf : NonAssocAlgebra.IsPerfect K A) : Subsingleton (SecondCohomology b) :=
  have htop := coboundarySubmodule_eq_top_of_card_one_isPerfect b hb hcard hperf
  ⟨fun x y ↦ by obtain ⟨θx, rfl⟩ := surjective_mkSecondCohomology b x
                obtain ⟨θy, rfl⟩ := surjective_mkSecondCohomology b y
                exact (mkSecondCohomology_eq_zero_iff.mpr (htop ▸ Submodule.mem_top)).trans
                  (mkSecondCohomology_eq_zero_iff.mpr (htop ▸ Submodule.mem_top)).symm⟩

/-- Every infinitesimal deformation of a $1$-dimensional perfect evolution algebra is trivial. -/
theorem isTrivialInfDef_of_card_one_isPerfect [Fintype ι] (b : Module.Basis ι K A)
    (hb : IsNaturalBasis b) (hcard : Fintype.card ι = 1) (hperf : NonAssocAlgebra.IsPerfect K A)
    (ν : InfinitesimalDeformation b) : IsTrivialInfDef b hb ν := by
  rw [isTrivialInfDef_iff, infDefEquiv_iff_sub_mem_coboundary hb,
    coboundarySubmodule_eq_top_of_card_one_isPerfect b hb hcard hperf]; exact Submodule.mem_top

/-- Every formal deformation of a $1$-dimensional perfect evolution algebra is trivial. -/
theorem isTrivialDeformation_of_card_one_isPerfect [Fintype ι] (b : Module.Basis ι K A)
    (hb : IsNaturalBasis b) (hcard : Fintype.card ι = 1) (hperf : NonAssocAlgebra.IsPerfect K A)
    (ν : FormalDeformation b) : IsTrivialDeformation b hb ν := by
  obtain ⟨i₀⟩ : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have huniq : ∀ j : ι, j = i₀ := fun j ↦ Fintype.card_le_one_iff.mp hcard.le j i₀
  have hω := structureMatrix_entry_ne_zero_of_card_one_isPerfect hb hcard hperf i₀
  let lam := FormalDeformation.undeformed b hb
  let fSeries : FormalDeformation b → PowerSeries K :=
    fun μ ↦ PowerSeries.mk fun m ↦ μ.structureCoeff m i₀ i₀
  have hmul_eq : ∀ μ : FormalDeformation b,
      μ.mulSeries (FormalSeriesModule.inl (R := K) (b i₀))
        (FormalSeriesModule.inl (R := K) (b i₀)) =
        fSeries μ • FormalSeriesModule.inl (R := K) (b i₀) := fun μ ↦ by
    ext m; rw [FormalDeformation.mulSeries_inl_coeff, FormalSeriesModule.coeff_smul_inl]
    simpa [fSeries] using repr_smul_single_card_one b hcard i₀ (μ.term m (b i₀) (b i₀))
  have hc0 : ∀ μ, PowerSeries.constantCoeff (fSeries μ) = structureMatrix b i₀ i₀ := fun μ ↦ by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk]
    exact congrArg (fun M ↦ M i₀ i₀) μ.structureCoeff_zero
  obtain ⟨u, hu⟩ := PowerSeries.isUnit_iff_constantCoeff.mpr (hc0 lam ▸ isUnit_iff_ne_zero.mpr hω)
  let g : PowerSeries K := fSeries ν * ↑(u⁻¹)
  have hg0 : PowerSeries.coeff 0 g = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, hc0 ν, ← hc0 lam, ← hu, ← map_mul,
      Units.mul_inv, map_one]
  let φ : FormalIso K A :=
    { term := fun m ↦ PowerSeries.coeff m g • LinearMap.id, term_zero := by rw [hg0, one_smul] }
  have hφ_inl : φ.applySeries (FormalSeriesModule.inl (R := K) (b i₀)) =
      g • FormalSeriesModule.inl (R := K) (b i₀) := by
    ext m; rw [FormalIso.applySeries_inl_coeff, FormalSeriesModule.coeff_smul_inl]; simp [φ]
  rw [isTrivialDeformation_iff, deformationEquiv_iff]
  refine ⟨φ, (deformationEquivVia_iff_basis ν lam φ).mpr fun i j ↦ ?_⟩
  rw [huniq i, huniq j, hmul_eq ν, φ.applySeries.map_smul, hφ_inl, (lam.mulSeries _).map_smul,
    lam.mulSeries.map_smul, LinearMap.smul_apply, hmul_eq lam, smul_smul, smul_smul, smul_smul,
    mul_assoc, show g * fSeries lam = fSeries ν by rw [← hu]; simp [g, mul_assoc], mul_comm]

/-- `OfMatrix (1 : Matrix (Fin 1) (Fin 1) K)` is an evolution $K$-algebra. -/
theorem isEvolutionAlgebra_ofMatrix_one_fin1 :
    IsEvolutionAlgebra K (OfMatrix (1 : Matrix (Fin 1) (Fin 1) K)) :=
  isEvolutionAlgebra_ofMatrix _

/-- The $1$-dimensional evolution algebra `OfMatrix (1 : Matrix (Fin 1) (Fin 1) K)` is perfect. -/
theorem isPerfect_ofMatrix_one_fin1 :
    NonAssocAlgebra.IsPerfect K (OfMatrix (1 : Matrix (Fin 1) (Fin 1) K)) := by
  rw [isPerfect_ofMatrix_iff_det_ne_zero, Matrix.det_one]; exact one_ne_zero

/-- Counterexample to unmodified 1D non-rigidity: every formal deformation on `Fin 1` is trivial. -/
theorem isTrivialDeformation_ofMatrix_one_fin1
    (ν : FormalDeformation (stdBasis (1 : Matrix (Fin 1) (Fin 1) K))) :
    IsTrivialDeformation (stdBasis (1 : Matrix (Fin 1) (Fin 1) K)) (isNaturalBasis_stdBasis _) ν :=
  isTrivialDeformation_of_card_one_isPerfect _ (isNaturalBasis_stdBasis _) (Fintype.card_fin 1)
    isPerfect_ofMatrix_one_fin1 ν

/-- Counterexample to unmodified 1D infinitesimal non-rigidity on `OfMatrix 1` (`Fin 1`). -/
theorem isTrivialInfDef_ofMatrix_one_fin1
    (ν : InfinitesimalDeformation (stdBasis (1 : Matrix (Fin 1) (Fin 1) K))) :
    IsTrivialInfDef (stdBasis (1 : Matrix (Fin 1) (Fin 1) K)) (isNaturalBasis_stdBasis _) ν :=
  isTrivialInfDef_of_card_one_isPerfect _ (isNaturalBasis_stdBasis _) (Fintype.card_fin 1)
    isPerfect_ofMatrix_one_fin1 ν

/-- Counterexample to unmodified 1D $\mathcal{H}^2 \ne 0$: `SecondCohomology` is `Subsingleton`. -/
theorem subsingleton_secondCohomology_ofMatrix_one_fin1 :
    Subsingleton (SecondCohomology (stdBasis (1 : Matrix (Fin 1) (Fin 1) K))) :=
  subsingleton_secondCohomology_of_card_one_isPerfect _ (isNaturalBasis_stdBasis _)
    (Fintype.card_fin 1) isPerfect_ofMatrix_one_fin1

/-- For any finite-dimensional perfect evolution algebra, $\dim_K \mathcal{B}^2 \le |B|$. -/
theorem finrank_coboundarySubmodule_le_card_of_isPerfect [Fintype ι]
    (b : Module.Basis ι K A) (hb : IsNaturalBasis b) (hperf : NonAssocAlgebra.IsPerfect K A) :
    Module.finrank K (coboundarySubmodule b) ≤ Fintype.card ι := by
  have : FiniteDimensional K A := Module.Finite.of_basis b
  have hinj_op : Function.Injective (evolutionOp b) :=
    LinearMap.injective_iff_surjective.mpr <| LinearMap.range_eq_top.mp <| by
      rwa [range_evolutionOp_eq_squareSubmodule b hb, ← NonAssocAlgebra.isPerfect_iff]
  have hoff_zero : ∀ φ ∈ coboundaryCocycleDomain b, ∀ i j : ι, i ≠ j →
      b.repr (φ (b j)) i = 0 := fun φ hφ i j hij ↦ by
    have hcoc := mem_cocycleSubmodule_iff.mp (mem_coboundaryCocycleDomain_iff.mp hφ) i j hij
    rw [coboundaryMap_basis_ne hb φ hij, neg_eq_zero] at hcoc
    have hop : evolutionOp b (b.repr (φ (b j)) i • b i + b.repr (φ (b i)) j • b j) = 0 := by
      simpa [map_add, map_smul, evolutionOp_basis] using hcoc
    simpa [b.repr_self, Finsupp.single_eq_of_ne hij] using
      congrArg (fun z ↦ b.repr z i) (hinj_op (hop.trans (map_zero _).symm))
  let diagMap : coboundaryCocycleDomain b →ₗ[K] (ι → K) :=
    { toFun := fun φ i ↦ b.repr (φ.1 (b i)) i, map_add' := fun _ _ ↦ funext fun _ ↦ by simp
      map_smul' := fun _ _ ↦ funext fun _ ↦ by simp }
  have hinj_diag : Function.Injective diagMap := fun φ ψ h ↦ Subtype.ext <|
    b.ext fun j ↦ b.repr.injective <| Finsupp.ext fun i ↦ by
      by_cases hij : i = j
      · subst hij; exact congrFun h i
      · rw [hoff_zero φ.1 φ.2 i j hij, hoff_zero ψ.1 ψ.2 i j hij]
  let cobRestrict : coboundaryCocycleDomain b →ₗ[K] cocycleSubmodule b :=
    { toFun := fun φ ↦ ⟨coboundaryMap K A φ.1, mem_coboundaryCocycleDomain_iff.mp φ.2⟩
      map_add' := fun _ _ ↦ by ext; simp, map_smul' := fun _ _ ↦ by ext; simp }
  have hrange : LinearMap.range cobRestrict = coboundarySubmodule b := by
    ext θ; simp only [LinearMap.mem_range, mem_coboundarySubmodule_iff]
    exact ⟨fun ⟨φ, h⟩ ↦ ⟨φ.1, congrArg Subtype.val h⟩,
      fun ⟨φ, hφ⟩ ↦ ⟨⟨φ, mem_coboundaryCocycleDomain_iff.mpr (hφ.symm ▸ θ.2)⟩, Subtype.ext hφ⟩⟩
  have : Module.Finite K (coboundaryCocycleDomain b) := Module.Finite.of_injective diagMap hinj_diag
  rw [← hrange, ← Module.finrank_pi (ι := ι) K]
  exact (LinearMap.finrank_range_le cobRestrict).trans
    (LinearMap.finrank_le_finrank_of_injective hinj_diag)

private theorem exists_cocycle_not_mem_coboundary_of_two_le_isPerfect [Fintype ι]
    {b : Module.Basis ι K A} (hb : IsNaturalBasis b) (hcard : 2 ≤ Fintype.card ι)
    (hperf : NonAssocAlgebra.IsPerfect K A) :
    ∃ ν₁ : cocycleSubmodule b, ν₁ ∉ coboundarySubmodule b := by
  by_contra hall; push Not at hall
  have htop : coboundarySubmodule b = ⊤ := eq_top_iff.mpr fun x _ ↦ hall x
  have hle := finrank_coboundarySubmodule_le_card_of_isPerfect b hb hperf
  rw [htop, finrank_top, finrank_cocycleSubmodule b] at hle
  have : Fintype.card ι < Fintype.card ι ^ 2 := by rw [sq]; nlinarith
  omega

private noncomputable def diagCocycle (b : Module.Basis ι K A) (β : ι → K) : cocycleSubmodule b :=
  ⟨cocycleOfDiag b (fun i ↦ β i • b i), cocycleOfDiag_mem_cocycleSubmodule b _⟩

private theorem exists_cocycle_not_mem_coboundary_of_not_isPerfect [Finite ι]
    {b : Module.Basis ι K A} (hb : IsNaturalBasis b) (hnp : ¬ NonAssocAlgebra.IsPerfect K A) :
    ∃ ν₁ : cocycleSubmodule b, ν₁ ∉ coboundarySubmodule b := by
  classical
  have := Fintype.ofFinite ι; have : FiniteDimensional K A := Module.Finite.of_basis b
  have hnot_inj : ¬ Function.Injective (evolutionOp b) := fun hinj ↦ hnp <| by
    rw [NonAssocAlgebra.isPerfect_iff, ← range_evolutionOp_eq_squareSubmodule b hb,
      LinearMap.range_eq_top]; exact LinearMap.injective_iff_surjective.mp hinj
  obtain ⟨v, hv_ker, hv_ne⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.ker_eq_bot.not.mpr hnot_inj)
  let α : ι → K := fun i ↦ b.repr v i; obtain ⟨i₀, hi₀⟩ : ∃ i₀ : ι, α i₀ ≠ 0 := by
    by_contra h0; push Not at h0
    exact hv_ne (b.repr.injective (Finsupp.ext fun i ↦ by simpa [α] using h0 i))
  have hα_sum : ∑ i : ι, α i • (b i * b i) = 0 := by
    have hop0 : evolutionOp b (∑ i : ι, α i • b i) = 0 := by
      rw [show (∑ i : ι, α i • b i) = v from b.sum_repr v]; exact LinearMap.mem_ker.mp hv_ker
    simpa [map_sum, map_smul, evolutionOp_basis] using hop0
  have heq310 : ∀ β : ι → K, diagCocycle b β ∈ coboundarySubmodule b →
      ∃ ξ : ι → K, ∑ i : ι, (2 * α i * ξ i) • (b i * b i) = - ∑ i : ι, (α i * β i) • b i := by
    intro β hmem; obtain ⟨ψ, hψ⟩ := mem_coboundarySubmodule_iff.mp hmem
    refine ⟨fun i ↦ b.repr (ψ (b i)) i, ?_⟩
    have hpt : ∀ i, ψ (b i * b i) - (2 * b.repr (ψ (b i)) i) • (b i * b i) = β i • b i := fun i ↦ by
      have hi := DFunLike.congr_fun (DFunLike.congr_fun hψ (b i)) (b i)
      rwa [coboundaryMap_basis_self hb ψ i, diagCocycle, cocycleOfDiag_basis_same] at hi
    have hψ_sum : ∑ i : ι, α i • ψ (b i * b i) = 0 := by
      simp_rw [← map_smul]; rw [← map_sum, hα_sum, map_zero]
    have hcomb : ∑ i : ι, α i • (ψ (b i * b i) - (2 * b.repr (ψ (b i)) i) • (b i * b i)) =
        ∑ i : ι, α i • (β i • b i) := Finset.sum_congr rfl fun i _ ↦ by rw [hpt i]
    simp only [smul_sub, Finset.sum_sub_distrib, hψ_sum, zero_sub, smul_smul] at hcomb
    exact (Finset.sum_congr rfl fun i _ ↦ by ring_nf).trans (neg_eq_iff_eq_neg.mp hcomb)
  by_cases htwo : (2 : K) = 0
  · refine ⟨diagCocycle b (fun _ ↦ 1), fun hmem ↦ ?_⟩; obtain ⟨ξ, hξ⟩ := heq310 (fun _ ↦ 1) hmem
    simp only [htwo, zero_mul, zero_smul, Finset.sum_const_zero, mul_one] at hξ
    have hi0_eq := congrArg (fun z ↦ b.repr z i₀) (neg_eq_zero.mp hξ.symm)
    rw [map_zero, Finsupp.zero_apply] at hi0_eq
    exact hi₀ ((show b.repr (∑ i : ι, α i • b i) i₀ = α i₀ by simp [α]).symm.trans hi0_eq)
  · by_contra hall; push Not at hall; let Λ : Finset ι := Finset.univ.filter fun i ↦ α i ≠ 0
    have hsum_Λ : ∀ f : ι → A, (∀ i, α i = 0 → f i = 0) → ∑ i : ι, f i = ∑ i ∈ Λ, f i :=
      fun f hf ↦ (Finset.sum_subset (Finset.subset_univ Λ) fun i _ hi ↦
        hf i (by simpa [Λ] using hi)).symm
    let W : Submodule K A := Submodule.span K (Set.range fun i : Λ ↦ b i.1 * b i.1)
    let U : Submodule K A := Submodule.span K (Set.range fun i : Λ ↦ b i.1)
    have hU_le_W : U ≤ W := Submodule.span_le.mpr <| by
      rintro _ ⟨⟨j, hjΛ⟩, rfl⟩; have hαj := (Finset.mem_filter.mp hjΛ).2
      obtain ⟨ξ₁, hξ₁⟩ := heq310 (fun _ ↦ 1) (hall (diagCocycle b (fun _ ↦ 1)))
      obtain ⟨ξ₂, hξ₂⟩ := heq310 (Function.update (fun _ ↦ (1 : K)) j (-1))
        (hall (diagCocycle b (Function.update (fun _ ↦ (1 : K)) j (-1))))
      have hsub := congrArg₂ (· - ·) hξ₁ hξ₂
      simp only [← Finset.sum_sub_distrib, ← sub_smul, sub_neg_eq_add,
        ← Finset.sum_neg_distrib, ← neg_smul] at hsub
      have hrhs : ∑ i : ι, (-(α i * 1) + α i * Function.update (fun _ ↦ (1 : K)) j (-1) i) •
          b i = (-2 * α j) • b j := Finset.sum_eq_single j
        (fun i _ hij ↦ by simp [Function.update_of_ne hij])
        (fun hj ↦ (hj (Finset.mem_univ j)).elim) |>.trans
          (by simp only [Function.update_self]; congr 1; ring)
      have hlhs_mem : (∑ i : ι, (2 * α i * ξ₁ i - 2 * α i * ξ₂ i) • (b i * b i)) ∈ W := by
        rw [hsum_Λ _ (fun i hi ↦ by simp [hi])]
        exact Submodule.sum_mem W fun i hi ↦
          Submodule.smul_mem W _ (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)
      rw [hrhs] at hsub; rw [hsub] at hlhs_mem
      have hsmul := W.smul_mem ((-2 * α j)⁻¹) hlhs_mem
      rwa [inv_smul_smul₀ (mul_ne_zero (neg_ne_zero.mpr htwo) hαj)] at hsmul
    have hdim_U : Module.finrank K U = Fintype.card Λ :=
      finrank_span_eq_card (b.linearIndependent.comp Subtype.val Subtype.val_injective)
    let T : (Λ → K) →ₗ[K] A := Fintype.linearCombination K (fun i : Λ ↦ b i.1 * b i.1)
    have hc₀_ne : (fun i : Λ ↦ α i.1) ≠ 0 :=
      fun h ↦ hi₀ (congrFun h ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩⟩)
    have hc₀_ker : (fun i : Λ ↦ α i.1) ∈ LinearMap.ker T := LinearMap.mem_ker.mpr <| by
      change ∑ i : Λ, α i.1 • (b i.1 * b i.1) = 0
      rw [Finset.univ_eq_attach, Λ.sum_attach (fun i ↦ α i • (b i * b i)),
        ← hsum_Λ _ (fun i hi ↦ by simp [hi])]; exact hα_sum
    have hker_pos : 0 < Module.finrank K (LinearMap.ker T) := by
      simpa using Submodule.finrank_lt_finrank_of_lt
        (bot_lt_iff_ne_bot.mpr fun hbot ↦ hc₀_ne ((Submodule.mem_bot K).mp (hbot ▸ hc₀_ker)))
    have hT_rn : Module.finrank K W + Module.finrank K (LinearMap.ker T) = Fintype.card Λ := by
      have h := LinearMap.finrank_range_add_finrank_ker T
      rwa [show LinearMap.range T = W from Fintype.range_linearCombination K _,
        Module.finrank_pi K] at h
    have hle_UW : Fintype.card Λ ≤ Module.finrank K W := hdim_U ▸ Submodule.finrank_mono hU_le_W
    omega

private theorem exists_cocycle_not_mem_coboundary_of_not_card_one_isPerfect [Fintype ι] [Nonempty ι]
    {b : Module.Basis ι K A} (hb : IsNaturalBasis b)
    (h : ¬ (Fintype.card ι = 1 ∧ NonAssocAlgebra.IsPerfect K A)) :
    ∃ ν₁ : cocycleSubmodule b, ν₁ ∉ coboundarySubmodule b := by
  by_cases hperf : NonAssocAlgebra.IsPerfect K A
  · have hne1 : Fintype.card ι ≠ 1 := fun hc ↦ h ⟨hc, hperf⟩; have := Fintype.card_pos (α := ι)
    exact exists_cocycle_not_mem_coboundary_of_two_le_isPerfect hb (by omega) hperf
  · exact exists_cocycle_not_mem_coboundary_of_not_isPerfect hb hperf

private theorem ofFirstOrder_nontrivial_of_not_mem_coboundary [Finite ι] {b : Module.Basis ι K A}
    (hb : IsNaturalBasis b) {ν₁ : cocycleSubmodule b} (hν₁ : ν₁ ∉ coboundarySubmodule b) :
    (FormalDeformation.ofFirstOrder b hb ν₁).IsFirstOrder ∧
      ¬ IsTrivialDeformation b hb (FormalDeformation.ofFirstOrder b hb ν₁) := by
  refine ⟨FormalDeformation.isFirstOrder_ofFirstOrder b hb ν₁, fun htriv ↦ hν₁ ?_⟩
  have hmem := infinitesimalCocycle_mem_coboundary_of_isTrivialDeformation hb htriv
  rwa [Subtype.ext ((FormalDeformation.coe_infinitesimalCocycle _).trans
    (FormalDeformation.ofFirstOrder_infinitesimal b hb ν₁))] at hmem

private theorem ofCocycle_nontrivial_of_not_mem_coboundary {b : Module.Basis ι K A}
    (hb : IsNaturalBasis b) {ν₁ : cocycleSubmodule b} (hν₁ : ν₁ ∉ coboundarySubmodule b) :
    ¬ IsTrivialInfDef b hb (InfinitesimalDeformation.ofCocycle b hb ν₁) := by
  rw [isTrivialInfDef_iff, infDefEquiv_iff_sub_mem_coboundary hb,
    InfinitesimalDeformation.toCocycle_undeformed, InfinitesimalDeformation.toCocycle_ofCocycle,
    zero_sub]
  exact fun h ↦ hν₁ (neg_neg ν₁ ▸ (coboundarySubmodule b).neg_mem h)

/-- Nontrivial first-order formal deformation exists iff not $1$-dimensional and perfect. -/
theorem exists_firstOrder_nontrivial_iff [Fintype ι] [Nonempty ι] {b : Module.Basis ι K A}
    (hb : IsNaturalBasis b) : (∃ ν : FormalDeformation b, ν.IsFirstOrder ∧
      ¬ IsTrivialDeformation b hb ν) ↔ ¬ (Fintype.card ι = 1 ∧ NonAssocAlgebra.IsPerfect K A) :=
  ⟨fun ⟨ν, _, hntriv⟩ ⟨hc, hp⟩ ↦ hntriv (isTrivialDeformation_of_card_one_isPerfect b hb hc hp ν),
    fun h ↦ let ⟨_, hν₁⟩ := exists_cocycle_not_mem_coboundary_of_not_card_one_isPerfect hb h
      ⟨_, ofFirstOrder_nontrivial_of_not_mem_coboundary hb hν₁⟩⟩

/-- Every evolution algebra of dimension $\ge 2$ admits a nontrivial first-order deformation. -/
theorem exists_firstOrder_nontrivial_of_two_le_card [Fintype ι] {b : Module.Basis ι K A}
    (hb : IsNaturalBasis b) (hcard : 2 ≤ Fintype.card ι) :
    ∃ ν : FormalDeformation b, ν.IsFirstOrder ∧ ¬ IsTrivialDeformation b hb ν :=
  have := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card ι)
  (exists_firstOrder_nontrivial_iff hb).mpr fun ⟨hc, _⟩ ↦ by omega

/-- Every nonregular evolution algebra admits a nontrivial first-order formal deformation. -/
theorem exists_firstOrder_nontrivial_of_not_isPerfect [Finite ι] {b : Module.Basis ι K A}
    (hb : IsNaturalBasis b) (hnp : ¬ NonAssocAlgebra.IsPerfect K A) :
    ∃ ν : FormalDeformation b, ν.IsFirstOrder ∧ ¬ IsTrivialDeformation b hb ν :=
  let ⟨_, hν₁⟩ := exists_cocycle_not_mem_coboundary_of_not_isPerfect hb hnp
  ⟨_, ofFirstOrder_nontrivial_of_not_mem_coboundary hb hν₁⟩

/-- Nontrivial order-$1$ formal deformation exists iff not $1$-dimensional and perfect. -/
theorem exists_order_one_nontrivial_iff [Fintype ι] [Nonempty ι] {b : Module.Basis ι K A}
    (hb : IsNaturalBasis b) :
    (∃ ν : FormalDeformation b, ν.IsOfOrder 1 ∧ ¬ IsTrivialDeformation b hb ν) ↔
      ¬ (Fintype.card ι = 1 ∧ NonAssocAlgebra.IsPerfect K A) :=
  ⟨fun ⟨ν, _, hntriv⟩ ⟨hc, hp⟩ ↦ hntriv (isTrivialDeformation_of_card_one_isPerfect b hb hc hp ν),
    fun h ↦ let ⟨ν, hfo, hntriv⟩ := (exists_firstOrder_nontrivial_iff hb).mpr h
      ⟨ν, FormalDeformation.isOfOrder_one_of_isFirstOrder_not_trivial hb hfo hntriv, hntriv⟩⟩

/-- Every evolution algebra of dimension $\ge 2$ admits a nontrivial order-$1$ deformation. -/
theorem exists_order_one_nontrivial_of_two_le_card [Fintype ι] {b : Module.Basis ι K A}
    (hb : IsNaturalBasis b) (hcard : 2 ≤ Fintype.card ι) :
    ∃ ν : FormalDeformation b, ν.IsOfOrder 1 ∧ ¬ IsTrivialDeformation b hb ν :=
  have := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card ι)
  (exists_order_one_nontrivial_iff hb).mpr fun ⟨hc, _⟩ ↦ by omega

/-- Every nonregular evolution algebra admits a nontrivial order-$1$ formal deformation. -/
theorem exists_order_one_nontrivial_of_not_isPerfect [Finite ι] {b : Module.Basis ι K A}
    (hb : IsNaturalBasis b) (hnp : ¬ NonAssocAlgebra.IsPerfect K A) :
    ∃ ν : FormalDeformation b, ν.IsOfOrder 1 ∧ ¬ IsTrivialDeformation b hb ν :=
  let ⟨ν, hfo, hntriv⟩ := exists_firstOrder_nontrivial_of_not_isPerfect hb hnp
  ⟨ν, FormalDeformation.isOfOrder_one_of_isFirstOrder_not_trivial hb hfo hntriv, hntriv⟩

/-- Literal refutation of unmodified 1D non-rigidity for first-order formal deformations. -/
theorem not_forall_firstOrder_nontrivial :
    ¬ ∀ (n : ℕ) [NeZero n] (M : Matrix (Fin n) (Fin n) K),
      ∃ ν : FormalDeformation (stdBasis M),
        ν.IsFirstOrder ∧ ¬ IsTrivialDeformation (stdBasis M) (isNaturalBasis_stdBasis M) ν :=
  fun h ↦ let ⟨ν, _, hntriv⟩ := h 1 (1 : Matrix (Fin 1) (Fin 1) K)
    hntriv (isTrivialDeformation_ofMatrix_one_fin1 ν)

/-- Nontrivial infinitesimal deformation exists iff not $1$-dimensional and perfect. -/
theorem exists_nontrivial_infDef_iff [Fintype ι] [Nonempty ι] {b : Module.Basis ι K A}
    (hb : IsNaturalBasis b) : (∃ ν : InfinitesimalDeformation b, ¬ IsTrivialInfDef b hb ν) ↔
      ¬ (Fintype.card ι = 1 ∧ NonAssocAlgebra.IsPerfect K A) :=
  ⟨fun ⟨ν, hntriv⟩ ⟨hc, hp⟩ ↦ hntriv (isTrivialInfDef_of_card_one_isPerfect b hb hc hp ν),
    fun h ↦ let ⟨_, hν₁⟩ := exists_cocycle_not_mem_coboundary_of_not_card_one_isPerfect hb h
      ⟨_, ofCocycle_nontrivial_of_not_mem_coboundary hb hν₁⟩⟩

/-- Every evolution algebra of dimension $\ge 2$ admits a nontrivial infinitesimal deformation. -/
theorem exists_nontrivial_infDef_of_two_le_card [Fintype ι] {b : Module.Basis ι K A}
    (hb : IsNaturalBasis b) (hcard : 2 ≤ Fintype.card ι) :
    ∃ ν : InfinitesimalDeformation b, ¬ IsTrivialInfDef b hb ν :=
  have := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card ι)
  (exists_nontrivial_infDef_iff hb).mpr fun ⟨hc, _⟩ ↦ by omega

/-- Every nonregular evolution algebra admits a nontrivial infinitesimal deformation. -/
theorem exists_nontrivial_infDef_of_not_isPerfect [Finite ι] {b : Module.Basis ι K A}
    (hb : IsNaturalBasis b) (hnp : ¬ NonAssocAlgebra.IsPerfect K A) :
    ∃ ν : InfinitesimalDeformation b, ¬ IsTrivialInfDef b hb ν :=
  let ⟨_, hν₁⟩ := exists_cocycle_not_mem_coboundary_of_not_isPerfect hb hnp
  ⟨_, ofCocycle_nontrivial_of_not_mem_coboundary hb hν₁⟩

/-- Literal refutation of unmodified 1D non-rigidity for infinitesimal deformations. -/
theorem not_forall_infDef_nontrivial :
    ¬ ∀ (n : ℕ) [NeZero n] (M : Matrix (Fin n) (Fin n) K),
      ∃ ν : InfinitesimalDeformation (stdBasis M),
        ¬ IsTrivialInfDef (stdBasis M) (isNaturalBasis_stdBasis M) ν :=
  fun h ↦ let ⟨ν, hntriv⟩ := h 1 (1 : Matrix (Fin 1) (Fin 1) K)
    hntriv (isTrivialInfDef_ofMatrix_one_fin1 ν)
end NonRigidityAndCounterexample

/-! ### 4. Cohomological classification of infinitesimal deformations -/

section CommRingCohomology
variable {ι R A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A] {b : Module.Basis ι R A}

/-- Equivalent formal deformations have infinitesimal cocycle difference in $\mathcal{B}^2$. -/
theorem infinitesimalCocycle_sub_mem_coboundary_of_deformationEquiv [Finite ι]
    {ν lam : FormalDeformation b} (h : DeformationEquiv ν lam) :
    lam.infinitesimalCocycle - ν.infinitesimalCocycle ∈ coboundarySubmodule b := by
  obtain ⟨φ, hφ⟩ := exists_endomorphism_of_deformationEquiv h
  refine mem_coboundarySubmodule_iff.mpr ⟨φ, LinearMap.ext fun u ↦ LinearMap.ext fun v ↦ ?_⟩
  simp only [coboundaryMap_apply, Submodule.coe_sub, LinearMap.sub_apply,
    FormalDeformation.coe_infinitesimalCocycle]; exact (hφ u v).symm

/-- Equivalent formal evolution deformations have identical classes in $\mathcal{H}^2$. -/
theorem mkSecondCohomology_infinitesimal_eq_of_deformationEquiv [Finite ι]
    {ν lam : FormalDeformation b} (h : DeformationEquiv ν lam) :
    mkSecondCohomology b lam.infinitesimalCocycle = mkSecondCohomology b ν.infinitesimalCocycle :=
  sub_eq_zero.mp <| map_sub (mkSecondCohomology b) _ _ ▸ mkSecondCohomology_eq_zero_iff.mpr
    (infinitesimalCocycle_sub_mem_coboundary_of_deformationEquiv h)

private noncomputable def infDefQuotToSecondCohomology (b : Module.Basis ι R A)
    (hb : IsNaturalBasis b) : InfDefQuot b hb → SecondCohomology b :=
  Quotient.lift (fun ν ↦ mkSecondCohomology b ν.toCocycle) fun ν lam h ↦ by
    have hmem := (infDefEquiv_iff_sub_mem_coboundary hb ν lam).mp
      ((infDefSetoid_rel b hb ν lam).mp h)
    rw [← sub_eq_zero, ← map_sub, mkSecondCohomology_eq_zero_iff, mem_coboundarySubmodule_iff]
    obtain ⟨φ, hφ⟩ := mem_coboundarySubmodule_iff.mp hmem
    refine ⟨-φ, ?_⟩
    rw [map_neg, hφ, Submodule.coe_sub, Submodule.coe_sub, neg_sub]

private theorem bijective_infDefQuotToSecondCohomology (b : Module.Basis ι R A)
    (hb : IsNaturalBasis b) : Function.Bijective (infDefQuotToSecondCohomology b hb) := by
  constructor
  · intro q₁ q₂ hq
    refine Quotient.inductionOn₂ q₁ q₂ (fun ν lam h ↦ ?_) hq
    change mkSecondCohomology b ν.toCocycle = mkSecondCohomology b lam.toCocycle at h
    rw [← sub_eq_zero, ← map_sub, mkSecondCohomology_eq_zero_iff,
      mem_coboundarySubmodule_iff] at h
    obtain ⟨φ, hφ⟩ := h
    refine (InfDefQuot.mk_eq_mk hb ν lam).mpr ((infDefEquiv_iff_sub_mem_coboundary hb ν lam).mpr ?_)
    rw [mem_coboundarySubmodule_iff]
    refine ⟨-φ, ?_⟩
    rw [map_neg, hφ, Submodule.coe_sub, Submodule.coe_sub, neg_sub]
  · intro c
    obtain ⟨θ, rfl⟩ := surjective_mkSecondCohomology b c
    refine ⟨Quotient.mk (infDefSetoid b hb) (InfinitesimalDeformation.ofCocycle b hb θ), ?_⟩
    change mkSecondCohomology b (InfinitesimalDeformation.ofCocycle b hb θ).toCocycle = _
    rw [InfinitesimalDeformation.toCocycle_ofCocycle]

/-- Bijection $\mathrm{InfDef}(\mathcal{E}) / {\sim} \simeq \mathcal{H}^2(\mathcal{E})$. -/
noncomputable def infDefQuotEquivSecondCohomology (b : Module.Basis ι R A)
    (hb : IsNaturalBasis b) : InfDefQuot b hb ≃ SecondCohomology b :=
  Equiv.ofBijective (infDefQuotToSecondCohomology b hb)
    (bijective_infDefQuotToSecondCohomology b hb)

@[simp] theorem infDefQuotEquivSecondCohomology_mk (b : Module.Basis ι R A)
    (hb : IsNaturalBasis b) (ν : InfinitesimalDeformation b) :
    infDefQuotEquivSecondCohomology b hb (Quotient.mk (infDefSetoid b hb) ν) =
      mkSecondCohomology b ν.toCocycle := by
  rfl

@[simp] theorem infDefQuotEquivSecondCohomology_symm_mk (b : Module.Basis ι R A)
    (hb : IsNaturalBasis b) (θ : cocycleSubmodule b) :
    (infDefQuotEquivSecondCohomology b hb).symm (mkSecondCohomology b θ) =
      Quotient.mk (infDefSetoid b hb) (InfinitesimalDeformation.ofCocycle b hb θ) := by
  exact (Equiv.symm_apply_eq (infDefQuotEquivSecondCohomology b hb)).mpr
    (by rw [infDefQuotEquivSecondCohomology_mk, InfinitesimalDeformation.toCocycle_ofCocycle])
end CommRingCohomology

section FieldCohomologyNontrivial
variable {ι K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]

/-- $\mathcal{H}^2(\mathcal{E})$ is nontrivial iff not $1$-dimensional and perfect. -/
theorem nontrivial_secondCohomology_iff [Fintype ι] [Nonempty ι] {b : Module.Basis ι K A}
    (hb : IsNaturalBasis b) : Nontrivial (SecondCohomology b) ↔
      ¬ (Fintype.card ι = 1 ∧ NonAssocAlgebra.IsPerfect K A) :=
  ⟨fun _ ⟨hcard, hperf⟩ ↦ not_subsingleton (SecondCohomology b)
      (subsingleton_secondCohomology_of_card_one_isPerfect b hb hcard hperf),
    fun h ↦ let ⟨ν₁, hν₁⟩ := exists_cocycle_not_mem_coboundary_of_not_card_one_isPerfect hb h
      ⟨⟨mkSecondCohomology b ν₁, 0, mt mkSecondCohomology_eq_zero_iff.mp hν₁⟩⟩⟩

/-- $\mathcal{H}^2(\mathcal{E})$ is nontrivial for every evolution algebra of dimension $\ge 2$. -/
theorem nontrivial_secondCohomology_of_two_le_card [Fintype ι] {b : Module.Basis ι K A}
    (hb : IsNaturalBasis b) (hcard : 2 ≤ Fintype.card ι) : Nontrivial (SecondCohomology b) :=
  have := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card ι)
  (nontrivial_secondCohomology_iff hb).mpr fun ⟨hc, _⟩ ↦ by omega

/-- $\mathcal{H}^2(\mathcal{E})$ is nontrivial for every nonregular evolution algebra. -/
theorem nontrivial_secondCohomology_of_not_isPerfect [Finite ι] {b : Module.Basis ι K A}
    (hb : IsNaturalBasis b) (hnp : ¬ NonAssocAlgebra.IsPerfect K A) :
    Nontrivial (SecondCohomology b) :=
  let ⟨ν₁, hν₁⟩ := exists_cocycle_not_mem_coboundary_of_not_isPerfect hb hnp
  ⟨⟨mkSecondCohomology b ν₁, 0, mt mkSecondCohomology_eq_zero_iff.mp hν₁⟩⟩

/-- Literal refutation of unmodified 1D nontriviality of second cohomology $\mathcal{H}^2$. -/
theorem not_forall_secondCohomology_nontrivial :
    ¬ ∀ (n : ℕ) [NeZero n] (M : Matrix (Fin n) (Fin n) K),
      Nontrivial (SecondCohomology (stdBasis M)) :=
  fun h ↦
    have : Subsingleton (SecondCohomology (stdBasis (1 : Matrix (Fin 1) (Fin 1) K))) :=
      subsingleton_secondCohomology_ofMatrix_one_fin1
    not_nontrivial (SecondCohomology (stdBasis (1 : Matrix (Fin 1) (Fin 1) K)))
      (h 1 (1 : Matrix (Fin 1) (Fin 1) K))
end FieldCohomologyNontrivial

end Papers.arxiv_2512_07002
