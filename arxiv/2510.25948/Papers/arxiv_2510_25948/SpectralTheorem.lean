module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quentin Labriet, Lucia Morey, Luc Vinet,
   "Algebraic interpretation of discrete families of matrix valued orthogonal polynomials",
   arXiv:2510.25948 (v2), https://arxiv.org/abs/2510.25948. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Diagonalizable
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Papers.arxiv_2510_25948.FreeModule
public import TauCeti.Analysis.Normed.Module.Dual.ClosedRangeCounterexample

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Matrix-Module Diagonalisability and Spectral Theorem

Formalization of the diagonalisability and spectral theorem results in Section 2.2 (*Free modules*)
of Labriet–Morey–Vinet, *Algebraic interpretation of discrete families of matrix valued orthogonal
polynomials* (`arXiv:2510.25948v2`):

1. $M_n(\mathbb{C})$-eigenbases (`IsMatEigenbasis`, `IsComplexEigenbasis`,
   `Matrix.IsDiagonalizable`) and Morita diagonalisability
   (`isMatEigenbasis_mapMatrixModule_of_complex`, `exists_complexEigenbasis_of_isMatEigenbasis`,
   `isDiagonalisable_mapMatrixModule_iff`).
2. Spectral theorem and countable-rank boundary:
   - In finite rank (`exists_isMatOrthonormal_eigenbasis_of_isMatSelfAdjoint_finite`), every
     self-adjoint $M_n(\mathbb{C})$-endomorphism of $V^n$ admits an orthonormal
     $M_n(\mathbb{C})$-eigenbasis with diagonal real eigenvalues.
   - Over countably infinite rank (`exists_countableRank_isMatSelfAdjoint_not_diagonalisable`), the
     statement in full generality fails: on `TauCeti.finiteSupportL2 ℂ` (a free
     $M_n(\mathbb{C})$-module of countably infinite rank), the self-adjoint Jacobi shift defines a
     self-adjoint $M_n(\mathbb{C})$-endomorphism of $V^n$ with no $M_n(\mathbb{C})$-eigenbasis
     for any $n \ge 1$.
-/

@[expose] public section

namespace Papers.arxiv_2510_25948

open Matrix
open scoped ComplexConjugate InnerProductSpace Matrix.Module

/-! ### 1. $M_n(\mathbb{C})$-Eigenbases and Diagonalisability -/

section Diagonalisability

/-- A family `e` is an $M_n(\mathbb{C})$-eigenbasis of `T` with matrix eigenvalues `Λ` when
`e` is an $M_n(\mathbb{C})$-basis of `M` and `T (e i) = Λ i • e i` for every `i`. -/
def IsMatEigenbasis {n : ℕ} {M ι : Type*} [AddCommGroup M]
    [Module (Matrix (Fin n) (Fin n) ℂ) M]
    (T : M →ₗ[Matrix (Fin n) (Fin n) ℂ] M)
    (e : Module.Basis ι (Matrix (Fin n) (Fin n) ℂ) M)
    (Λ : ι → Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∀ i : ι, T (e i) = Λ i • e i

/-- A `ℂ`-linear endomorphism `H` has a `ℂ`-eigenbasis indexed by `ι` with eigenvalues `d`. -/
def IsComplexEigenbasis {V ι : Type*} [AddCommGroup V] [Module ℂ V] (H : V →ₗ[ℂ] V)
    (v : Module.Basis ι ℂ V) (d : ι → ℂ) : Prop :=
  ∀ i : ι, H (v i) = d i • v i

/-- Forward direction of Lemma `\label{lem:Diagonalisability}`: if `H : V →ₗ[ℂ] V` admits a
`ℂ`-eigenbasis `v` indexed by `ι × Fin n`, then `complexBasisToModuleBasis v` is an
$M_n(\mathbb{C})$-eigenbasis of `H.mapMatrixModule (Fin n)` with diagonal eigenvalues. -/
theorem isMatEigenbasis_mapMatrixModule_of_complex {n : ℕ} {V ι : Type*}
    [AddCommGroup V] [Module ℂ V] {H : V →ₗ[ℂ] V} (v : Module.Basis (ι × Fin n) ℂ V)
    (d : ι × Fin n → ℂ) (hv : IsComplexEigenbasis H v d) :
    IsMatEigenbasis (H.mapMatrixModule (Fin n)) (complexBasisToModuleBasis v)
      (fun i ↦ Matrix.diagonal fun j ↦ d (i, j)) := by
  intro i
  ext j
  rw [LinearMap.mapMatrixModule_apply, LinearMap.compLeft_apply, Function.comp_apply,
    complexBasisToModuleBasis_apply, hv (i, j), Matrix.Module.smul_apply]
  simp [Matrix.diagonal_apply]

/-- Backward direction of Lemma `\label{lem:Diagonalisability}`: if `G(H)` admits an
$M_n(\mathbb{C})$-eigenbasis `e` with diagonalisable matrix eigenvalues `Λ`, then `H` admits a
`ℂ`-eigenbasis indexed by `ι × Fin n`. -/
theorem exists_complexEigenbasis_of_isMatEigenbasis {n : ℕ} {V ι : Type*} [NeZero n]
    [AddCommGroup V] [Module ℂ V] {H : V →ₗ[ℂ] V}
    (e : Module.Basis ι (Matrix (Fin n) (Fin n) ℂ) (Fin n → V))
    (Λ : ι → Matrix (Fin n) (Fin n) ℂ) (he : IsMatEigenbasis (H.mapMatrixModule (Fin n)) e Λ)
    (hdiag : ∀ i : ι, (Λ i).IsDiagonalizable) :
    ∃ (v : Module.Basis (ι × Fin n) ℂ V) (d : ι × Fin n → ℂ), IsComplexEigenbasis H v d := by
  choose u d hspec using fun i ↦ Matrix.isDiagonalizable_iff.mp (hdiag i)
  let P : ι → (Matrix (Fin n) (Fin n) ℂ)ˣ := fun i ↦ (u i)⁻¹
  have hP : ∀ i : ι, (P i : Matrix (Fin n) (Fin n) ℂ) * Λ i =
      Matrix.diagonal (d i) * (P i : Matrix (Fin n) (Fin n) ℂ) := by
    intro i
    have hmul := congrArg (· * (P i : Matrix (Fin n) (Fin n) ℂ)) (hspec i)
    dsimp only [P] at hmul ⊢
    rwa [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one] at hmul
  let ub := e.unitsSMul P
  have hu : IsMatEigenbasis (H.mapMatrixModule (Fin n)) ub (fun i ↦ Matrix.diagonal (d i)) := by
    intro i
    have hsmul : ub i = (P i : Matrix (Fin n) (Fin n) ℂ) • (e i) := Module.Basis.unitsSMul_apply i
    calc
      (H.mapMatrixModule (Fin n)) (ub i) = (P i : Matrix (Fin n) (Fin n) ℂ) •
          ((H.mapMatrixModule (Fin n)) (e i)) := by
        rw [hsmul, LinearMap.map_smul]
      _ = ((P i : Matrix (Fin n) (Fin n) ℂ) * Λ i) • e i := by rw [he i, smul_smul]
      _ = (Matrix.diagonal (d i) * (P i : Matrix (Fin n) (Fin n) ℂ)) • e i := by rw [hP i]
      _ = Matrix.diagonal (d i) • ub i := by rw [← smul_smul, ← hsmul]
  refine ⟨moduleBasisToComplexBasis ub, fun p ↦ d p.1 p.2, fun ⟨i, j⟩ ↦ ?_⟩
  have hcomp := congr_fun (hu i) j
  rw [moduleBasisToComplexBasis_apply]
  change H (ub i j) = d i j • ub i j
  simpa [LinearMap.mapMatrixModule_apply, Matrix.diagonal_apply] using hcomp

/-- Combined Lemma `\label{lem:Diagonalisability}` for fixed rank index `ι`: `H` admits a
`ℂ`-eigenbasis indexed by `ι × Fin n` if and only if `G(H)` admits an
$M_n(\mathbb{C})$-eigenbasis indexed by `ι` with diagonalisable matrix eigenvalues. -/
theorem isDiagonalisable_mapMatrixModule_iff {n : ℕ} {V ι : Type*} [NeZero n]
    [AddCommGroup V] [Module ℂ V] (H : V →ₗ[ℂ] V) :
    (∃ (v : Module.Basis (ι × Fin n) ℂ V) (d : ι × Fin n → ℂ), IsComplexEigenbasis H v d) ↔
      ∃ (e : Module.Basis ι (Matrix (Fin n) (Fin n) ℂ) (Fin n → V))
        (Λ : ι → Matrix (Fin n) (Fin n) ℂ),
        IsMatEigenbasis (H.mapMatrixModule (Fin n)) e Λ ∧
          ∀ i : ι, (Λ i).IsDiagonalizable := by
  constructor
  · rintro ⟨v, d, hv⟩
    exact ⟨complexBasisToModuleBasis v, fun i ↦ Matrix.diagonal fun j ↦ d (i, j),
      isMatEigenbasis_mapMatrixModule_of_complex v d hv,
      fun i ↦ Matrix.isDiagonalizable_diagonal _⟩
  · rintro ⟨e, Λ, he, hdiag⟩
    exact exists_complexEigenbasis_of_isMatEigenbasis e Λ he hdiag

end Diagonalisability

/-!
### 2. Spectral Theorem & Refuted Countable-Rank Case
-/

section SpectralTheorem

/-- Repaired finite-rank Corollary: if `V` is a
finite-dimensional complex inner product space whose dimension is divisible by `n ≥ 1`, then
every self-adjoint $M_n(\mathbb{C})$-endomorphism `T` of `Fin n → V` admits an orthonormal
$M_n(\mathbb{C})$-eigenbasis with diagonal real eigenvalues. -/
theorem exists_isMatOrthonormal_eigenbasis_of_isMatSelfAdjoint_finite {n r : ℕ} {V : Type*}
    [NeZero n] [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (hdim : Module.finrank ℂ V = r * n)
    {T : (Fin n → V) →ₗ[Matrix (Fin n) (Fin n) ℂ] (Fin n → V)}
    (hT : IsMatSelfAdjoint (n := n) T) :
    ∃ (e : Module.Basis (Fin r) (Matrix (Fin n) (Fin n) ℂ) (Fin n → V))
      (d : Fin r → Fin n → ℝ),
      IsMatOrthonormal (n := n) e ∧
        IsMatEigenbasis T e (fun i ↦ Matrix.diagonal fun j ↦ (d i j : ℂ)) := by
  have hSym : (cornerOp n T).IsSymmetric :=
    (isMatSelfAdjoint_iff_isSymmetric_cornerOp T).mp hT
  let eb := hSym.eigenvectorBasis hdim
  let v : Module.Basis (Fin r × Fin n) ℂ V :=
    eb.toBasis.reindex finProdFinEquiv.symm
  let e : Module.Basis (Fin r) (Matrix (Fin n) (Fin n) ℂ) (Fin n → V) :=
    complexBasisToModuleBasis v
  let d : Fin r → Fin n → ℝ :=
    fun i j ↦ hSym.eigenvalues hdim (finProdFinEquiv (i, j))
  refine ⟨e, d, ?_, ?_⟩
  · rw [isMatOrthonormal_complexBasisToModuleBasis_iff, orthonormal_iff_ite]
    intro p q
    simp only [v, Module.Basis.coe_reindex, OrthonormalBasis.coe_toBasis,
      Function.comp_apply, Equiv.symm_symm]
    simpa [(finProdFinEquiv (m := r) (n := n)).injective.eq_iff] using
      (orthonormal_iff_ite.mp eb.orthonormal) (finProdFinEquiv p) (finProdFinEquiv q)
  · have hcov : IsComplexEigenbasis (cornerOp n T) v (fun p ↦ (d p.1 p.2 : ℂ)) := by
      intro p
      simp only [v, d, Module.Basis.coe_reindex, OrthonormalBasis.coe_toBasis,
        Function.comp_apply, Equiv.symm_symm]
      exact hSym.apply_eigenvectorBasis hdim (finProdFinEquiv p)
    have hG := isMatEigenbasis_mapMatrixModule_of_complex v (fun p ↦ (d p.1 p.2 : ℂ)) hcov
    simpa [e, mapMatrixModule_cornerOp] using hG

/-- Canonical unit basis vector `|k⟩` in `TauCeti.finiteSupportL2 ℂ`. -/
noncomputable def finiteSupportVec (k : ℕ) : TauCeti.finiteSupportL2 ℂ :=
  ⟨lp.single 2 k (E := fun _ : ℕ ↦ ℂ) (1 : ℂ), by
    rw [TauCeti.mem_finiteSupportL2_iff]
    refine (Set.finite_singleton k).subset fun n hn ↦ ?_
    simp only [Function.mem_support, ne_eq, Set.mem_singleton_iff] at hn ⊢
    by_contra hne
    exact hn (by simp [lp.single_apply, hne])⟩

/-- Orthonormality of the canonical basis vectors `(finiteSupportVec k)_k` in
`TauCeti.finiteSupportL2 ℂ`. -/
theorem finiteSupportVec_orthonormal : Orthonormal ℂ finiteSupportVec := by
  rw [orthonormal_iff_ite]
  intro i j
  change ⟪lp.single 2 i (E := fun _ : ℕ ↦ ℂ) (1 : ℂ),
    lp.single 2 j (E := fun _ : ℕ ↦ ℂ) (1 : ℂ)⟫_ℂ = if i = j then 1 else 0
  rw [lp.inner_single_left, lp.single_apply, Pi.single_apply]
  by_cases hij : j = i
  · subst hij; simp
  · simp

/-- Countable orthonormal `ℂ`-basis of `TauCeti.finiteSupportL2 ℂ`. -/
noncomputable def finiteSupportBasis : Module.Basis ℕ ℂ (TauCeti.finiteSupportL2 ℂ) :=
  Module.Basis.mk finiteSupportVec_orthonormal.linearIndependent
    (by
      rintro ⟨x, hx⟩ -
      have hx_fin : (Function.support fun k : ℕ ↦ x k).Finite :=
        (TauCeti.mem_finiteSupportL2_iff _ x).mp hx
      let s : Finset ℕ := hx_fin.toFinset
      have hsum : (⟨x, hx⟩ : TauCeti.finiteSupportL2 ℂ) =
          ∑ k ∈ s, x k • finiteSupportVec k := by
        apply Subtype.ext
        apply lp.ext
        funext i
        rw [Submodule.coe_sum, lp.coeFn_sum, Finset.sum_apply]
        have hterm : ∀ k : ℕ,
            (↑(x k • finiteSupportVec k) : lp (fun _ : ℕ ↦ ℂ) 2) i =
              if i = k then x k else 0 := by
          intro k
          rw [Submodule.coe_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
          change x k * lp.single 2 k (E := fun _ : ℕ ↦ ℂ) (1 : ℂ) i = _
          rw [lp.single_apply, Pi.single_apply]
          split_ifs <;> simp
        simp_rw [hterm, Finset.sum_ite_eq]
        split_ifs with hi
        · rfl
        · simpa [s, Function.mem_support] using hi
      rw [hsum]
      exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩))

@[simp]
theorem finiteSupportBasis_apply (k : ℕ) :
    finiteSupportBasis k = finiteSupportVec k := by
  simp [finiteSupportBasis]

private theorem inner_finiteSupportBasis (i j : ℕ) :
    ⟪finiteSupportBasis i, finiteSupportBasis j⟫_ℂ = if i = j then 1 else 0 := by
  rw [finiteSupportBasis_apply, finiteSupportBasis_apply]
  exact orthonormal_iff_ite.mp finiteSupportVec_orthonormal i j

/-- The unilateral Jacobi shift operator `S e_0 = e_1`, `S e_{k+1} = e_k + e_{k+2}` on
`TauCeti.finiteSupportL2 ℂ`. -/
private noncomputable def jacobiShift :
    TauCeti.finiteSupportL2 ℂ →ₗ[ℂ] TauCeti.finiteSupportL2 ℂ :=
  finiteSupportBasis.constr ℂ fun k ↦ match k with
    | 0 => finiteSupportBasis 1
    | k + 1 => finiteSupportBasis k + finiteSupportBasis (k + 2)

private theorem jacobiShift_zero :
    jacobiShift (finiteSupportBasis 0) = finiteSupportBasis 1 := by
  dsimp only [jacobiShift]
  exact finiteSupportBasis.constr_basis ℂ _ 0

private theorem jacobiShift_succ (k : ℕ) :
    jacobiShift (finiteSupportBasis (k + 1)) =
      finiteSupportBasis k + finiteSupportBasis (k + 2) := by
  dsimp only [jacobiShift]
  exact finiteSupportBasis.constr_basis ℂ _ (k + 1)

private theorem jacobiShift_isSymmetric : jacobiShift.IsSymmetric := by
  intro x y
  rw [← finiteSupportBasis.linearCombination_repr x,
    ← finiteSupportBasis.linearCombination_repr y,
    Finsupp.linearCombination_apply, Finsupp.linearCombination_apply,
    Finsupp.sum, Finsupp.sum]
  simp_rw [map_sum, LinearMap.map_smul, inner_sum, sum_inner, inner_smul_left, inner_smul_right]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hij : ⟪jacobiShift (finiteSupportBasis j), finiteSupportBasis i⟫_ℂ =
      ⟪finiteSupportBasis j, jacobiShift (finiteSupportBasis i)⟫_ℂ := by
    cases j with
    | zero =>
      cases i with
      | zero =>
        rw [jacobiShift_zero, inner_finiteSupportBasis, inner_finiteSupportBasis]
        simp
      | succ m =>
        rw [jacobiShift_zero, jacobiShift_succ, inner_add_right,
          inner_finiteSupportBasis, inner_finiteSupportBasis, inner_finiteSupportBasis]
        cases m <;> simp
    | succ k =>
      cases i with
      | zero =>
        rw [jacobiShift_succ, jacobiShift_zero, inner_add_left,
          inner_finiteSupportBasis, inner_finiteSupportBasis, inner_finiteSupportBasis]
        cases k <;> simp
      | succ m =>
        rw [jacobiShift_succ, jacobiShift_succ, inner_add_left, inner_add_right]
        simp_rw [inner_finiteSupportBasis]
        have heq1 : (k = m + 1) ↔ (k + 1 = m + 2) := by omega
        have heq2 : (k + 2 = m + 1) ↔ (k + 1 = m) := by omega
        simp_rw [heq1, heq2]
        ring
  rw [hij]

private theorem jacobiShift_no_eigenvector (μ : ℂ) (v : TauCeti.finiteSupportL2 ℂ)
    (hv : v ≠ 0) : jacobiShift v ≠ μ • v := by
  let r := finiteSupportBasis.repr v
  have hne : r.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    apply hv
    apply finiteSupportBasis.repr.injective
    simp only [map_zero]
    exact Finsupp.support_eq_empty.mp hemp
  let M := r.support.max' hne
  have hM : r M ≠ 0 := Finsupp.mem_support_iff.mp (r.support.max'_mem hne)
  have hle : ∀ k ∈ r.support, k ≤ M := fun k hk ↦ Finset.le_max' r.support k hk
  have hcoef : ∀ k : ℕ, finiteSupportBasis.repr (jacobiShift v) k =
      (if 1 ≤ k then r (k - 1) else 0) + r (k + 1) := by
    intro k
    have hvsum : v = ∑ j ∈ r.support, r j • finiteSupportBasis j := by
      have hl := finiteSupportBasis.linearCombination_repr v
      rw [Finsupp.linearCombination_apply, Finsupp.sum] at hl
      exact hl.symm
    have hJv : jacobiShift v = ∑ j ∈ r.support, r j • jacobiShift (finiteSupportBasis j) := by
      conv_lhs => rw [hvsum]
      simp only [map_sum, LinearMap.map_smul]
    have hrep : finiteSupportBasis.repr (jacobiShift v) =
        ∑ j ∈ r.support, r j • finiteSupportBasis.repr (jacobiShift (finiteSupportBasis j)) := by
      rw [hJv]
      simp only [map_sum, LinearEquiv.map_smul]
    have heval : ∀ (s : Finset ℕ) (f : ℕ → (ℕ →₀ ℂ)),
        (∑ j ∈ s, f j) k = ∑ j ∈ s, f j k := by
      intro s f
      classical
      induction s using Finset.induction with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finsupp.coe_add, Pi.add_apply, ih, Finset.sum_insert ha]
    rw [hrep, heval]
    have hterm : ∀ j ∈ r.support,
        (r j • finiteSupportBasis.repr (jacobiShift (finiteSupportBasis j))) k =
          (if j + 1 = k then r j else 0) +
            (if 1 ≤ j ∧ j - 1 = k then r j else 0) := by
      intro j _
      rw [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
      cases j with
      | zero =>
        rw [jacobiShift_zero, Module.Basis.repr_self, Finsupp.single_apply]
        have hk0 : ¬ (1 ≤ (0 : ℕ) ∧ (0 : ℕ) - 1 = k) := by omega
        have heq : ((0 : ℕ) + 1 = k) ↔ ((1 : ℕ) = k) := by omega
        simp only [hk0, ↓reduceIte, add_zero, heq]
        by_cases h1 : (1 : ℕ) = k <;> simp [h1]
      | succ j =>
        rw [jacobiShift_succ, LinearEquiv.map_add, Module.Basis.repr_self,
          Module.Basis.repr_self, Finsupp.coe_add, Pi.add_apply,
          Finsupp.single_apply, Finsupp.single_apply]
        have e1 : (1 ≤ j + 1 ∧ j + 1 - 1 = k) ↔ j = k := by omega
        have e2 : (j + 1 + 1 = k) ↔ j + 2 = k := by omega
        simp_rw [e1, e2]
        by_cases h1 : j = k <;> by_cases h2 : j + 2 = k <;> simp [h1, h2]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    congr 1
    · by_cases hk : 1 ≤ k
      · simp only [hk, ↓reduceIte]
        by_cases hmem : k - 1 ∈ r.support
        · rw [Finset.sum_eq_single (k - 1)]
          · simp [show k - 1 + 1 = k by omega]
          · intro j _ hjk
            split_ifs with hji
            · exact absurd (by omega) hjk
            · rfl
          · intro hnot; exact absurd hmem hnot
        · rw [Finset.sum_eq_zero, Finsupp.notMem_support_iff.mp hmem]
          intro j hj
          split_ifs with hji
          · subst hji; exact absurd hj (by simpa using hmem)
          · rfl
      · simp only [hk, ↓reduceIte]
        exact Finset.sum_eq_zero fun j _ ↦ by split_ifs with hji <;> [omega; rfl]
    · by_cases hmem : k + 1 ∈ r.support
      · rw [Finset.sum_eq_single (k + 1)]
        · simp
        · intro j _ hjk
          split_ifs with hji
          · exact absurd (by omega) hjk
          · rfl
        · intro hnot; exact absurd hmem hnot
      · rw [Finset.sum_eq_zero, Finsupp.notMem_support_iff.mp hmem]
        intro j hj
        split_ifs with hji
        · exact absurd (show j = k + 1 by omega ▸ hj) hmem
        · rfl
  intro heq
  have hcM1 := congrArg (fun x ↦ finiteSupportBasis.repr x (M + 1)) heq
  rw [hcoef (M + 1), map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at hcM1
  have hM1not : M + 1 ∉ r.support := fun hmem ↦ absurd (hle (M + 1) hmem) (by omega)
  have hM2not : M + 2 ∉ r.support := fun hmem ↦ absurd (hle (M + 2) hmem) (by omega)
  rw [Finsupp.notMem_support_iff.mp hM1not, Finsupp.notMem_support_iff.mp hM2not] at hcM1
  simp only [Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel, add_zero, mul_zero] at hcM1
  exact hM hcM1

/-- Statement note — refuted countable-rank case for Corollary
`\label{coro:SelfAdjointDiagonalisability}`: for every $n \ge 1$,
`Fin n → TauCeti.finiteSupportL2 ℂ` is a free Hermitian $M_n(\mathbb{C})$-module of countably
infinite rank (with explicit orthonormal basis), yet the self-adjoint $M_n(\mathbb{C})$-endomorphism
`G(jacobiShift)` admits no $M_n(\mathbb{C})$-eigenbasis over any index type. -/
theorem exists_countableRank_isMatSelfAdjoint_not_diagonalisable (n : ℕ) [NeZero n] :
    ∃ (T : (Fin n → TauCeti.finiteSupportL2 ℂ) →ₗ[Matrix (Fin n) (Fin n) ℂ]
        (Fin n → TauCeti.finiteSupportL2 ℂ))
      (b0 : Module.Basis ℕ (Matrix (Fin n) (Fin n) ℂ) (Fin n → TauCeti.finiteSupportL2 ℂ)),
      IsMatOrthonormal (n := n) b0 ∧
      IsMatSelfAdjoint (n := n) T ∧
      ∀ (ι : Type*) (e : Module.Basis ι (Matrix (Fin n) (Fin n) ℂ)
          (Fin n → TauCeti.finiteSupportL2 ℂ))
        (Λ : ι → Matrix (Fin n) (Fin n) ℂ),
        ¬ IsMatEigenbasis T e Λ := by
  let b0 : Module.Basis ℕ (Matrix (Fin n) (Fin n) ℂ) (Fin n → TauCeti.finiteSupportL2 ℂ) :=
    complexNatBasisToModuleBasis finiteSupportBasis
  let T := jacobiShift.mapMatrixModule (Fin n)
  refine ⟨T, b0, ?_, ?_, ?_⟩
  · rw [isMatOrthonormal_iff]
    intro i j
    ext a b
    rw [matInner_fun_apply, complexNatBasisToModuleBasis_apply, complexNatBasisToModuleBasis_apply,
      inner_finiteSupportBasis]
    by_cases hij : i = j
    · subst hij
      by_cases hab : a = b
      · subst hab; simp
      · simp [hab, Fin.val_ne_of_ne (Ne.symm hab)]
    · have hne : n * j + b.1 ≠ n * i + a.1 := by
        intro h
        apply hij
        have := congrArg (fun m ↦ (natBlockEquiv n).symm m) h
        have ha : natBlockEquiv n (i, a) = n * i + a.1 := rfl
        have hb : natBlockEquiv n (j, b) = n * j + b.1 := rfl
        rw [← ha, ← hb, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at this
        exact (Prod.mk.inj this).1.symm
      simp [hij, hne]
  · exact (isMatSelfAdjoint_mapMatrixModule_iff (n := n) jacobiShift).mpr jacobiShift_isSymmetric
  · intro ι e Λ he
    classical
    let cb := moduleBasisToComplexBasis e
    have hι : Nonempty ι := by
      by_contra hne
      rw [not_nonempty_iff] at hne
      have hsub : Subsingleton (TauCeti.finiteSupportL2 ℂ) := by
        exact ⟨fun x y ↦ by
          have hx := cb.linearCombination_repr x
          have hy := cb.linearCombination_repr y
          rw [Finsupp.linearCombination_apply, Finsupp.sum] at hx hy
          rw [Finset.sum_eq_zero (fun p _ ↦ hne.elim p.1)] at hx hy
          rw [← hx, ← hy]⟩
      have h01 : finiteSupportBasis 0 = finiteSupportBasis 1 := Subsingleton.elim _ _
      exact absurd (finiteSupportBasis.injective h01) (by omega)
    obtain ⟨i0⟩ := hι
    let Mlin : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ) := Matrix.toLin' (Λ i0)ᵀ
    have hfinNontriv : Nontrivial (Fin n → ℂ) :=
      ⟨⟨Pi.single (0 : Fin n) 1, 0, fun h ↦ one_ne_zero (congr_fun h 0)⟩⟩
    obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue Mlin
    obtain ⟨u, huEig, huNe⟩ := Module.End.HasEigenvalue.exists_hasEigenvector hμ
    have huVec : ∀ k : Fin n, (∑ j : Fin n, u j * Λ i0 j k) = μ * u k := by
      intro k
      have hk := congr_fun (Module.End.mem_eigenspace_iff.mp huEig) k
      simpa [Mlin, Matrix.mulVec, dotProduct, mul_comm] using hk
    let v : TauCeti.finiteSupportL2 ℂ := ∑ j : Fin n, u j • e i0 j
    have hvNe : v ≠ 0 := by
      intro hv0
      have hlin : ∑ p ∈ Finset.image (Prod.mk i0) Finset.univ,
          (if p.1 = i0 then u p.2 else 0) • cb p = 0 := by
        rw [Finset.sum_image (fun a _ b _ hab ↦ (Prod.mk.inj hab).2)]
        simpa [v, cb] using hv0
      have hzero := linearIndependent_iff'.mp cb.linearIndependent
        (Finset.image (Prod.mk i0) Finset.univ) (fun p ↦ if p.1 = i0 then u p.2 else 0) hlin
      apply huNe
      ext j
      have hj := hzero (i0, j) (Finset.mem_image_of_mem (Prod.mk i0) (Finset.mem_univ j))
      simpa using hj
    have hvEig : jacobiShift v = μ • v := by
      calc
        jacobiShift v = ∑ j : Fin n, u j • jacobiShift (e i0 j) := by
          simp [v, map_sum]
        _ = ∑ j : Fin n, u j • (∑ k : Fin n, Λ i0 j k • e i0 k) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hcomp := congr_fun (he i0) j
          have hTj : jacobiShift (e i0 j) = (T (e i0)) j := rfl
          rw [hTj, hcomp]
          rfl
        _ = ∑ k : Fin n, (∑ j : Fin n, u j * Λ i0 j k) • e i0 k := by
          simp_rw [Finset.smul_sum, smul_smul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_smul]
        _ = ∑ k : Fin n, (μ * u k) • e i0 k := by
          refine Finset.sum_congr rfl fun k _ ↦ by rw [huVec k]
        _ = μ • v := by
          simp [v, Finset.smul_sum, smul_smul]
    exact jacobiShift_no_eigenvector μ v hvNe hvEig

end SpectralTheorem

end Papers.arxiv_2510_25948
