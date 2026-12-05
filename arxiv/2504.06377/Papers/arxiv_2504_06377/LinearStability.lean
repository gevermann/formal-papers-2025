module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yashee Sinha, Priya B. Jain, Antonio Mihara,
   Rene O. Medrano-T, Ján Mináč, Lyle E. Muller, Roberto C. Budzinski, "Geometric perspective of
   linear stability in finite networks of nonlinear oscillators", arXiv:2504.06377,
   https://arxiv.org/abs/2504.06377. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2504_06377.Defs

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Linearization, Circulant Jacobian Spectrum, and Operator Stability Formula

Formalizes the perturbation expansion, exact Fréchet derivative, circulant Jacobian
diagonalization, and complex-valued operator eigenvalue criterion for $q$-states in finite
Kuramoto networks from Sinha et al., *Geometric perspective of linear stability in finite networks
of nonlinear oscillators* (`arXiv:2504.06377v1`):

1. **Exact perturbation expansion and Fréchet derivative**: `kuramotoRHS_qState_add_eq`,
   `kuramotoLinearization`, and `hasFDerivAt_kuramotoRHS_qState`.
2. **Circulant Jacobian matrix formulation**: `kuramotoLinearizationMatrix`,
   `kuramotoLinearizationGen`, `kuramotoLinearization_eq_mulVec`,
   `kuramotoLinearizationMatrix_rowCirculant`, and `kuramotoLinearization_rowCirculant_eq_mulVec`.
3. **DFT spectral eigenvalues $\lambda_{m,q}$ and linear stability predicate**:
   `kuramotoJacobianMatrix`, `kuramotoJacobianMatrix_mulVec_circulantPosEigvec`,
   `stabilityEigenvalue`, `jacobian_eigval_eq_stabilityEigenvalue_of_symm`,
   `stabilityEigenvalue_zero_mode`, `stabilityEigenvalue_neg_q`, and `IsQStateLinearlyStable`.
4. **Complex-valued operator stability formula and largest-eigenvalue selection**:
   `cdtModeRealEigval`, `cdtStabilityEigenvalue`,
   `cdtStabilityEigenvalue_eq_stabilityEigenvalue_of_zero_lag`, `IsCdtQStateLinearlyStable`,
   `cdtStabilityEigenvalue_le_zero_of_isMax`, and `isCdtQStateLinearlyStable_of_strictMax`.

## Main declarations

* `Papers.«arxiv-2504.06377».kuramotoRHS_qState_add_eq`,
  `Papers.«arxiv-2504.06377».kuramotoLinearization`,
  `Papers.«arxiv-2504.06377».hasFDerivAt_kuramotoRHS_qState`.
* `Papers.«arxiv-2504.06377».kuramotoLinearizationMatrix`,
  `Papers.«arxiv-2504.06377».kuramotoLinearizationGen`,
  `Papers.«arxiv-2504.06377».kuramotoLinearization_eq_mulVec`,
  `Papers.«arxiv-2504.06377».kuramotoLinearization_rowCirculant_eq_mulVec`.
* `Papers.«arxiv-2504.06377».kuramotoJacobianMatrix`,
  `Papers.«arxiv-2504.06377».kuramotoJacobianMatrix_mulVec_circulantPosEigvec`,
  `Papers.«arxiv-2504.06377».stabilityEigenvalue`,
  `Papers.«arxiv-2504.06377».jacobian_eigval_eq_stabilityEigenvalue_of_symm`,
  `Papers.«arxiv-2504.06377».IsQStateLinearlyStable`,
  `Papers.«arxiv-2504.06377».isQStateLinearlyStable_neg`.
* `Papers.«arxiv-2504.06377».cdtModeRealEigval`,
  `Papers.«arxiv-2504.06377».cdtStabilityEigenvalue`,
  `Papers.«arxiv-2504.06377».cdtStabilityEigenvalue_eq_stabilityEigenvalue_of_zero_lag`,
  `Papers.«arxiv-2504.06377».IsCdtQStateLinearlyStable`,
  `Papers.«arxiv-2504.06377».cdtStabilityEigenvalue_le_zero_of_isMax`,
  `Papers.«arxiv-2504.06377».isCdtQStateLinearlyStable_of_strictMax`.

## Source correspondence

Corresponds to `arxiv.tex` (`arXiv:2504.06377v1`):
- Section 1 (`\label{eq:eigenvalues_stability}`, lines 98–107) and Appendix
  `\label{sec:linear_stability_appendix}` (`\label{eq:perturbation}`–`\label{eq:preeigen}`,
  `\label{eq:ktheigval}`, lines 238–331).
- Section 2 (`\label{eq:eigenvalues_cdt_stability}`, lines 140–145).

## Formalization notes

* In `arXiv:2504.06377v1` line 260, the index order of $M$ is written $M_{kj} = A_{jk} \cos(\dots)$
  while Eq. `\label{eq:matrix}` uses $\bm{M}\bm{\eta} - \mathrm{diag}(\bm{\eta})\bm{M}\bm{1}$;
  formalized with row-major indexing $M^{(q)}_{jk} = A_{jk}\cos(\theta^{(q)}_k - \theta^{(q)}_j)$
  in `kuramotoLinearizationMatrix` so that `kuramotoLinearization_eq_mulVec` holds verbatim.
* Line 145 writes $\lambda_{m,q} \le 0$ for linear stability whereas lines 107 and 331 require
  strict inequality $\lambda_{m,q} < 0$ for all $m \in \{1, \dots, N-1\}$; formalized with strict
  `< 0` in `IsQStateLinearlyStable` and `IsCdtQStateLinearlyStable`.
-/

@[expose] public section

namespace Papers.arxiv_2504_06377

open scoped BigOperators Matrix

/-! ### Section 1: Perturbation Expansion and Exact Fréchet Derivative at $q$-States -/

/-- Exact trigonometric expansion of `kuramotoRHS` under a perturbation `qState N q + η`:
$\dot{\eta}_j = \varepsilon \sum_k A_{jk}[\sin(\theta^{(q)}_k - \theta^{(q)}_j)\cos(\eta_k - \eta_j)
+ \cos(\theta^{(q)}_k - \theta^{(q)}_j)\sin(\eta_k - \eta_j)]$. -/
theorem kuramotoRHS_qState_add_eq (N : ℕ) (ε : ℝ) (A : Matrix (Fin N) (Fin N) ℝ)
    (q : ℤ) (η : Fin N → ℝ) (j : Fin N) :
    kuramotoRHS N ε A (qState N q + η) j =
      ε * ∑ k : Fin N, A j k *
        (Real.sin (qState N q k - qState N q j) * Real.cos (η k - η j) +
          Real.cos (qState N q k - qState N q j) * Real.sin (η k - η j)) := by
  rw [kuramotoRHS_apply]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have harg : (qState N q + η) k - (qState N q + η) j =
      (qState N q k - qState N q j) + (η k - η j) := by
    simp only [Pi.add_apply]; ring
  rw [harg, Real.sin_add]

/-- Linearized Kuramoto operator $L^{(q)}(\eta)_j =
\varepsilon \sum_{k=0}^{N-1} A_{jk} \cos(\theta^{(q)}_k - \theta^{(q)}_j) (\eta_k - \eta_j)$
around the $q$-state $\bm{\theta}^{(q)}$. -/
noncomputable def kuramotoLinearization (N : ℕ) (ε : ℝ) (A : Matrix (Fin N) (Fin N) ℝ)
    (q : ℤ) : (Fin N → ℝ) →ₗ[ℝ] (Fin N → ℝ) where
  toFun η j := ε * ∑ k : Fin N, A j k * Real.cos (qState N q k - qState N q j) * (η k - η j)
  map_add' η₁ η₂ := by
    ext j
    simp only [Pi.add_apply]
    have hsum : ∑ k : Fin N, A j k * Real.cos (qState N q k - qState N q j) *
          (η₁ k + η₂ k - (η₁ j + η₂ j)) =
        (∑ k : Fin N, A j k * Real.cos (qState N q k - qState N q j) * (η₁ k - η₁ j)) +
          ∑ k : Fin N, A j k * Real.cos (qState N q k - qState N q j) * (η₂ k - η₂ j) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsum, mul_add]
  map_smul' c η := by
    ext j
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    have hsum : ∑ k : Fin N, A j k * Real.cos (qState N q k - qState N q j) *
          (c * η k - c * η j) =
        c * ∑ k : Fin N, A j k * Real.cos (qState N q k - qState N q j) * (η k - η j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsum]; ring

theorem kuramotoLinearization_def (N : ℕ) (ε : ℝ) (A : Matrix (Fin N) (Fin N) ℝ) (q : ℤ) :
    kuramotoLinearization N ε A q =
      { toFun := fun η j ↦
          ε * ∑ k : Fin N, A j k * Real.cos (qState N q k - qState N q j) * (η k - η j)
        map_add' := (kuramotoLinearization N ε A q).map_add'
        map_smul' := (kuramotoLinearization N ε A q).map_smul' } := rfl

@[simp, grind =] theorem kuramotoLinearization_apply (N : ℕ) (ε : ℝ)
    (A : Matrix (Fin N) (Fin N) ℝ) (q : ℤ) (η : Fin N → ℝ) (j : Fin N) :
    kuramotoLinearization N ε A q η j =
      ε * ∑ k : Fin N, A j k * Real.cos (qState N q k - qState N q j) * (η k - η j) := rfl

/-- Constant perturbations lie in the kernel of `kuramotoLinearization` (translational zero
mode). -/
@[simp] theorem kuramotoLinearization_const (N : ℕ) (ε : ℝ) (A : Matrix (Fin N) (Fin N) ℝ)
    (q : ℤ) (c : ℝ) :
    kuramotoLinearization N ε A q (fun _ ↦ c) = 0 := by
  ext j
  simp only [kuramotoLinearization_apply, sub_self, mul_zero, Finset.sum_const_zero, Pi.zero_apply]

/-- **Exact Fréchet differentiability of `kuramotoRHS` at `qState N q`**: the continuous linear
map induced by `kuramotoLinearization N ε A q` is the exact total derivative of
`kuramotoRHS N ε A` at `qState N q`. -/
theorem hasFDerivAt_kuramotoRHS_qState (N : ℕ) (ε : ℝ) (A : Matrix (Fin N) (Fin N) ℝ) (q : ℤ) :
    HasFDerivAt (kuramotoRHS N ε A)
      (LinearMap.toContinuousLinearMap (kuramotoLinearization N ε A q)) (qState N q) := by
  have hpi : HasFDerivAt
      (fun (θ : Fin N → ℝ) (j : Fin N) ↦ ε * ∑ k : Fin N, A j k * Real.sin (θ k - θ j))
      (ContinuousLinearMap.pi fun j ↦
        ε • ∑ k : Fin N, A j k • (Real.cos (qState N q k - qState N q j) •
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) k -
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) j)))
      (qState N q) := by
    refine hasFDerivAt_pi.mpr fun j ↦ ?_
    have hterm : ∀ k ∈ (Finset.univ : Finset (Fin N)),
        HasFDerivAt (fun θ : Fin N → ℝ ↦ A j k * Real.sin (θ k - θ j))
          (A j k • (Real.cos (qState N q k - qState N q j) •
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) k -
              ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) j)))
          (qState N q) := by
      intro k _
      have hdiff : HasFDerivAt (fun θ : Fin N → ℝ ↦ θ k - θ j)
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) k -
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) j)
          (qState N q) :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) k).hasFDerivAt.sub
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) j).hasFDerivAt
      exact ((Real.hasDerivAt_sin (qState N q k - qState N q j)).comp_hasFDerivAt
        (qState N q) hdiff).const_mul (A j k)
    simpa only [Finset.sum_apply] using (HasFDerivAt.sum hterm).const_mul ε
  refine hpi.congr_fderiv ?_
  ext η
  simp only [ContinuousLinearMap.pi_apply, smul_apply, sum_apply, sub_apply,
    ContinuousLinearMap.proj_apply, LinearMap.coe_toContinuousLinearMap',
    kuramotoLinearization_apply, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ by ring

/-! ### Section 2: Matrix Formulation and Row-Circulant Jacobian -/

/-- The cosine-weighted adjacency matrix
$M^{(q)}_{jk} = A_{jk} \cos(\theta^{(q)}_k - \theta^{(q)}_j)$
appearing in the matrix form of the linearized Kuramoto dynamics. -/
noncomputable def kuramotoLinearizationMatrix (N : ℕ) (A : Matrix (Fin N) (Fin N) ℝ) (q : ℤ) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun j k ↦ A j k * Real.cos (qState N q k - qState N q j)

theorem kuramotoLinearizationMatrix_def (N : ℕ) (A : Matrix (Fin N) (Fin N) ℝ) (q : ℤ) :
    kuramotoLinearizationMatrix N A q =
      Matrix.of fun j k ↦ A j k * Real.cos (qState N q k - qState N q j) := rfl

@[simp, grind =] theorem kuramotoLinearizationMatrix_apply (N : ℕ)
    (A : Matrix (Fin N) (Fin N) ℝ) (q : ℤ) (j k : Fin N) :
    kuramotoLinearizationMatrix N A q j k = A j k * Real.cos (qState N q k - qState N q j) := rfl

/-- Matrix-vector representation $\dot{\eta} = \varepsilon (M^{(q)} \eta -
\mathrm{diagonal}(M^{(q)} \mathbf{1}) \eta)$ of `kuramotoLinearization`. -/
theorem kuramotoLinearization_eq_mulVec (N : ℕ) (ε : ℝ) (A : Matrix (Fin N) (Fin N) ℝ)
    (q : ℤ) (η : Fin N → ℝ) :
    kuramotoLinearization N ε A q η =
      ε • ((kuramotoLinearizationMatrix N A q -
        Matrix.diagonal (kuramotoLinearizationMatrix N A q *ᵥ 1)) *ᵥ η) := by
  ext j
  simp only [kuramotoLinearization_apply, Pi.smul_apply, smul_eq_mul, Matrix.sub_mulVec,
    Pi.sub_apply, Matrix.mulVec_diagonal]
  simp only [Matrix.mulVec, dotProduct, kuramotoLinearizationMatrix_apply, Pi.one_apply, mul_one,
    Finset.sum_mul, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ by ring

/-- Generating vector $m^{(q)}_r = a_r \cos(2\pi q r / N)$ of `kuramotoLinearizationMatrix` on a
row-circulant network $A = \mathrm{rowCirculant}(a)$. -/
noncomputable def kuramotoLinearizationGen (N : ℕ) (a : Fin N → ℝ) (q : ℤ) (r : Fin N) : ℝ :=
  a r * Real.cos (qState N q r)

theorem kuramotoLinearizationGen_def (N : ℕ) (a : Fin N → ℝ) (q : ℤ) :
    kuramotoLinearizationGen N a q = fun r : Fin N ↦ a r * Real.cos (qState N q r) := rfl

@[grind =] theorem kuramotoLinearizationGen_apply (N : ℕ) (a : Fin N → ℝ) (q : ℤ) (r : Fin N) :
    kuramotoLinearizationGen N a q r = a r * Real.cos (qState N q r) := rfl

/-- When $A = \mathrm{rowCirculant}(a)$, `kuramotoLinearizationMatrix` is row-circulant with
generator `kuramotoLinearizationGen N a q`. -/
theorem kuramotoLinearizationMatrix_rowCirculant (N : ℕ) (a : Fin N → ℝ) (q : ℤ) :
    kuramotoLinearizationMatrix N (Matrix.rowCirculant a) q =
      Matrix.rowCirculant (kuramotoLinearizationGen N a q) := by
  ext j k
  simp only [kuramotoLinearizationMatrix_apply, Matrix.rowCirculant_apply,
    kuramotoLinearizationGen_apply]
  have hcos : Real.cos (qState N q k - qState N q j) = Real.cos (qState N q (k - j)) := by
    simpa only [sub_zero] using cos_qState_sub q k j 0
  rw [hcos]

/-- Row-circulant Jacobian matrix $J^{(q)} = \varepsilon (\mathrm{rowCirculant}(m^{(q)}) -
(\sum_{r=0}^{N-1} m^{(q)}_r) I)$ governing linear stability of the $q$-state. -/
noncomputable def kuramotoJacobianMatrix (N : ℕ) (ε : ℝ) (a : Fin N → ℝ) (q : ℤ) :
    Matrix (Fin N) (Fin N) ℝ :=
  ε • (Matrix.rowCirculant (kuramotoLinearizationGen N a q) -
    (∑ r : Fin N, kuramotoLinearizationGen N a q r) • (1 : Matrix (Fin N) (Fin N) ℝ))

theorem kuramotoJacobianMatrix_def (N : ℕ) (ε : ℝ) (a : Fin N → ℝ) (q : ℤ) :
    kuramotoJacobianMatrix N ε a q =
      ε • (Matrix.rowCirculant (kuramotoLinearizationGen N a q) -
        (∑ r : Fin N, kuramotoLinearizationGen N a q r) • (1 : Matrix (Fin N) (Fin N) ℝ)) := rfl

/-- On a row-circulant network, `kuramotoLinearization` acts via `kuramotoJacobianMatrix`:
$\dot{\eta} = \varepsilon (\mathrm{rowCirculant}(m^{(q)}) -
(\sum_{r=0}^{N-1} m^{(q)}_r) I) \eta$. -/
theorem kuramotoLinearization_rowCirculant_eq_mulVec (N : ℕ) (ε : ℝ) (a : Fin N → ℝ)
    (q : ℤ) (η : Fin N → ℝ) :
    kuramotoLinearization N ε (Matrix.rowCirculant a) q η =
      kuramotoJacobianMatrix N ε a q *ᵥ η := by
  rw [kuramotoLinearization_eq_mulVec, kuramotoLinearizationMatrix_rowCirculant,
    kuramotoJacobianMatrix_def, Matrix.smul_mulVec]
  congr 2
  have hdiag :
      Matrix.diagonal (Matrix.rowCirculant (kuramotoLinearizationGen N a q) *ᵥ (1 : Fin N → ℝ)) =
        (∑ r : Fin N, kuramotoLinearizationGen N a q r) • (1 : Matrix (Fin N) (Fin N) ℝ) := by
    ext u v
    have : NeZero N := ⟨(Fin.pos u).ne'⟩
    have hrow : (Matrix.rowCirculant (kuramotoLinearizationGen N a q) *ᵥ (1 : Fin N → ℝ)) u =
        ∑ r : Fin N, kuramotoLinearizationGen N a q r := by
      simp only [Matrix.mulVec, dotProduct, Matrix.rowCirculant_apply, Pi.one_apply, mul_one]
      exact Fintype.sum_equiv (Equiv.subRight u) _ _ fun _ ↦ rfl
    simp only [Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs with huv
    · rw [hrow, mul_one]
    · rw [mul_zero]
  rw [hdiag]

/-! ### Section 3: Fourier Eigenvalues of the Jacobian and Stability Criterion $\lambda_{m,q}$ -/

/-- Canonical representative `z mod N` in `Fin N` for an integer Fourier mode index `z : ℤ`. -/
def modeIndex (N : ℕ) [NeZero N] (z : ℤ) : Fin N :=
  ⟨(z % (N : ℤ)).toNat, by
    have hpos : (0 : ℤ) < (N : ℤ) := Int.ofNat_lt.mpr (NeZero.pos N)
    have hlt := Int.emod_lt_of_pos z hpos
    have hnn := Int.emod_nonneg z hpos.ne'
    omega⟩

@[simp, grind =] theorem val_modeIndex (N : ℕ) [NeZero N] (z : ℤ) :
    (modeIndex N z : ℕ) = (z % (N : ℤ)).toNat := rfl

private lemma cos_qState_mul_exp_pos (N : ℕ) [NeZero N] (q : ℤ) (m r : Fin N) :
    ((Real.cos (qState N q r) : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (r : ℂ) / (N : ℂ)) =
      (Complex.exp (2 * Real.pi * Complex.I * (modeIndex N (q + (m : ℤ)) : ℂ) * (r : ℂ) /
          (N : ℂ)) +
        Complex.exp (2 * Real.pi * Complex.I * (modeIndex N (-q + (m : ℤ)) : ℂ) * (r : ℂ) /
          (N : ℂ))) / 2 := by
  have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hcast_eq : ∀ (z : ℤ),
      Complex.exp (2 * Real.pi * Complex.I * ((modeIndex N z : ℕ) : ℂ) * (r : ℂ) /
        (N : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * (z : ℂ) * (r : ℂ) / (N : ℂ)) := by
    intro z
    have hval : ((modeIndex N z : ℕ) : ℂ) = ((z % (N : ℤ) : ℤ) : ℂ) := by
      have hnonneg : 0 ≤ z % (N : ℤ) := Int.emod_nonneg z (Nat.cast_ne_zero.mpr (NeZero.ne N))
      have htoNat : ((z % (N : ℤ)).toNat : ℤ) = z % (N : ℤ) := Int.toNat_of_nonneg hnonneg
      rw [val_modeIndex, ← Int.cast_natCast, htoNat]
    have hmod : z % (N : ℤ) = z - (N : ℤ) * (z / (N : ℤ)) := by
      linarith [Int.emod_add_mul_ediv z (N : ℤ)]
    have hshift : 2 * Real.pi * Complex.I * ((modeIndex N z : ℕ) : ℂ) * (r : ℂ) /
          (N : ℂ) =
        2 * Real.pi * Complex.I * (z : ℂ) * (r : ℂ) / (N : ℂ) +
          ((-(z / (N : ℤ)) * (r : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      rw [hval, hmod]; push_cast; field_simp [hNne]; ring
    rw [hshift, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [hcast_eq (q + (m : ℤ)), hcast_eq (-q + (m : ℤ))]
  have hcos : ((Real.cos (qState N q r) : ℝ) : ℂ) =
      (Complex.exp ((qState N q r : ℂ) * Complex.I) +
        Complex.exp (-(qState N q r : ℂ) * Complex.I)) / 2 := by
    rw [Complex.ofReal_cos, Complex.cos]
  rw [hcos, add_div, add_mul, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div,
    ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  refine congrArg₂ (· + ·) (congrArg Complex.exp ?_) (congrArg Complex.exp ?_)
  · simp only [qState_apply]; push_cast; ring
  · simp only [qState_apply]; push_cast; ring

/-- DFT eigenvalue identity for the cosine-weighted generator `kuramotoLinearizationGen N a q`:
its $m$-th positive-phase DFT eigenvalue equals
$(\hat{H}(q + m) + \hat{H}(-q + m)) / 2$. -/
theorem circulantPosEigval_kuramotoLinearizationGen {N : ℕ} [NeZero N] (a : Fin N → ℝ)
    (q : ℤ) (m : Fin N) :
    Matrix.CirculantFourier.circulantPosEigval (fun r ↦ (kuramotoLinearizationGen N a q r : ℂ)) m =
      (Matrix.CirculantFourier.circulantPosEigval (fun r ↦ (a r : ℂ)) (modeIndex N (q + (m : ℤ))) +
        Matrix.CirculantFourier.circulantPosEigval (fun r ↦ (a r : ℂ))
          (modeIndex N (-q + (m : ℤ)))) / 2 := by
  simp only [Matrix.CirculantFourier.circulantPosEigval_apply, kuramotoLinearizationGen_apply,
    Complex.ofReal_mul]
  rw [← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [mul_assoc, cos_qState_mul_exp_pos]
  ring

/-- **Fourier mode eigenvector theorem for `kuramotoJacobianMatrix`**:
for every $m : \mathrm{Fin}\,N$, `Matrix.CirculantFourier.circulantPosEigvec N m` is an eigenvector
of the complexified Jacobian $(J^{(q)})_{\mathbb{C}}$ with eigenvalue
$\varepsilon ((\hat{H}(q + m) + \hat{H}(-q + m)) / 2 - \sum_{r=0}^{N-1} m^{(q)}_r)$. -/
theorem kuramotoJacobianMatrix_mulVec_circulantPosEigvec {N : ℕ} [NeZero N] (ε : ℝ)
    (a : Fin N → ℝ) (q : ℤ) (m : Fin N) :
    (kuramotoJacobianMatrix N ε a q).map Complex.ofReal *ᵥ
        Matrix.CirculantFourier.circulantPosEigvec N m =
      ((ε : ℂ) *
        ((Matrix.CirculantFourier.circulantPosEigval (fun r ↦ (a r : ℂ))
            (modeIndex N (q + (m : ℤ))) +
          Matrix.CirculantFourier.circulantPosEigval (fun r ↦ (a r : ℂ))
            (modeIndex N (-q + (m : ℤ)))) / 2 -
          ∑ r : Fin N, (kuramotoLinearizationGen N a q r : ℂ))) •
        Matrix.CirculantFourier.circulantPosEigvec N m := by
  have hmap : (kuramotoJacobianMatrix N ε a q).map Complex.ofReal =
      (ε : ℂ) • (Matrix.rowCirculant (fun r ↦ (kuramotoLinearizationGen N a q r : ℂ)) -
        (∑ r : Fin N, (kuramotoLinearizationGen N a q r : ℂ)) •
          (1 : Matrix (Fin N) (Fin N) ℂ)) := by
    ext j k
    simp only [kuramotoJacobianMatrix_def, Matrix.map_apply, Matrix.smul_apply, Matrix.sub_apply,
      Matrix.rowCirculant_apply, Matrix.one_apply, smul_eq_mul, Complex.ofReal_mul,
      Complex.ofReal_sub, Complex.ofReal_sum]
    split_ifs <;> simp
  rw [hmap, Matrix.smul_mulVec, Matrix.sub_mulVec,
    Matrix.CirculantFourier.rowCirculant_mulVec_circulantPosEigvec, Matrix.smul_mulVec,
    Matrix.one_mulVec, ← sub_smul, smul_smul, circulantPosEigval_kuramotoLinearizationGen]

/-- The stability eigenvalue $\lambda_{m,q} = \varepsilon (\frac{\hat{H}(q+m) + \hat{H}(q-m)}{2} -
\hat{H}(q))$ for a symmetric real circulant generator `a`, where
$\hat{H}(z) = \sum_{r=0}^{N-1} a_r \cos(2\pi z r / N)$. -/
noncomputable def stabilityEigenvalue (N : ℕ) (ε : ℝ) (a : Fin N → ℝ) (m q : ℤ) : ℝ :=
  ε * (((∑ r : Fin N, a r * Real.cos (2 * Real.pi * ((q + m : ℤ) : ℝ) * (r : ℝ) / (N : ℝ))) +
        (∑ r : Fin N, a r * Real.cos (2 * Real.pi * ((q - m : ℤ) : ℝ) * (r : ℝ) / (N : ℝ)))) / 2 -
      (∑ r : Fin N, a r * Real.cos (2 * Real.pi * (q : ℝ) * (r : ℝ) / (N : ℝ))))

theorem stabilityEigenvalue_def (N : ℕ) (ε : ℝ) (a : Fin N → ℝ) (m q : ℤ) :
    stabilityEigenvalue N ε a m q =
      ε * (((∑ r : Fin N, a r * Real.cos (2 * Real.pi * ((q + m : ℤ) : ℝ) * (r : ℝ) / (N : ℝ))) +
            (∑ r : Fin N,
              a r * Real.cos (2 * Real.pi * ((q - m : ℤ) : ℝ) * (r : ℝ) / (N : ℝ)))) / 2 -
          (∑ r : Fin N, a r * Real.cos (2 * Real.pi * (q : ℝ) * (r : ℝ) / (N : ℝ)))) := rfl

private lemma circulantPosEigval_modeIndex_eq_sum_cos_of_symm {N : ℕ} [NeZero N] {a : Fin N → ℝ}
    (hsymm : ∀ r : Fin N, a (-r) = a r) (z : ℤ) :
    Matrix.CirculantFourier.circulantPosEigval (fun r ↦ (a r : ℂ)) (modeIndex N z) =
      ((∑ r : Fin N, a r * Real.cos (2 * Real.pi * (z : ℝ) * (r : ℝ) / (N : ℝ)) : ℝ) : ℂ) := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [Matrix.CirculantFourier.circulantPosEigval_eq_circulantEigval_neg,
    Matrix.CirculantFourier.circulantEigval_real_neg_of_symm hsymm,
    Matrix.CirculantFourier.circulantEigval_real_eq_ofReal_sum_cos_of_symm hsymm]
  congr 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  congr 1
  have hval : ((modeIndex N z : ℕ) : ℝ) = ((z % (N : ℤ) : ℤ) : ℝ) := by
    have hnonneg : 0 ≤ z % (N : ℤ) := Int.emod_nonneg z (Nat.cast_ne_zero.mpr (NeZero.ne N))
    have htoNat : ((z % (N : ℤ)).toNat : ℤ) = z % (N : ℤ) := Int.toNat_of_nonneg hnonneg
    rw [val_modeIndex, ← Int.cast_natCast, htoNat]
  have hmod : z % (N : ℤ) = z - (N : ℤ) * (z / (N : ℤ)) := by
    linarith [Int.emod_add_mul_ediv z (N : ℤ)]
  have hshift : 2 * Real.pi * ((modeIndex N z : ℕ) : ℝ) * (r : ℝ) / (N : ℝ) =
      2 * Real.pi * (z : ℝ) * (r : ℝ) / (N : ℝ) +
        ((-(z / (N : ℤ)) * (r : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by
    rw [hval, hmod]; push_cast; field_simp [hNne]; ring
  rw [hshift, Real.cos_add_int_mul_two_pi]

/-- When `a` is even-symmetric (`∀ r, a (-r) = a r`), the $m$-th Fourier eigenvalue of the
Jacobian `kuramotoJacobianMatrix N ε a q` is real and equals `stabilityEigenvalue N ε a m q`. -/
theorem jacobian_eigval_eq_stabilityEigenvalue_of_symm {N : ℕ} [NeZero N] (ε : ℝ)
    {a : Fin N → ℝ} (hsymm : ∀ r : Fin N, a (-r) = a r) (q : ℤ) (m : Fin N) :
    (kuramotoJacobianMatrix N ε a q).map Complex.ofReal *ᵥ
        Matrix.CirculantFourier.circulantPosEigvec N m =
      (stabilityEigenvalue N ε a m q : ℂ) •
        Matrix.CirculantFourier.circulantPosEigvec N m := by
  rw [kuramotoJacobianMatrix_mulVec_circulantPosEigvec,
    circulantPosEigval_modeIndex_eq_sum_cos_of_symm hsymm (q + (m : ℤ)),
    circulantPosEigval_modeIndex_eq_sum_cos_of_symm hsymm (-q + (m : ℤ))]
  have hneg_cos : ∑ r : Fin N, a r * Real.cos (2 * Real.pi * ((-q + (m : ℤ) : ℤ) : ℝ) *
        (r : ℝ) / (N : ℝ)) =
      ∑ r : Fin N, a r * Real.cos (2 * Real.pi * ((q - (m : ℤ) : ℤ) : ℝ) *
        (r : ℝ) / (N : ℝ)) := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    congr 1
    have hang : 2 * Real.pi * ((-q + (m : ℤ) : ℤ) : ℝ) * (r : ℝ) / (N : ℝ) =
        -(2 * Real.pi * ((q - (m : ℤ) : ℤ) : ℝ) * (r : ℝ) / (N : ℝ)) := by push_cast; ring
    rw [hang, Real.cos_neg]
  have hsum_gen : (∑ r : Fin N, (kuramotoLinearizationGen N a q r : ℂ)) =
      ((∑ r : Fin N, a r * Real.cos (2 * Real.pi * (q : ℝ) * (r : ℝ) / (N : ℝ)) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_sum]; rfl
  rw [hneg_cos, hsum_gen, stabilityEigenvalue_def]
  push_cast
  rfl

/-- At perturbation mode $m = 0$, $\lambda_{0,q} = 0$ (translational zero eigenvalue). -/
@[simp, grind =] theorem stabilityEigenvalue_zero_mode (N : ℕ) (ε : ℝ) (a : Fin N → ℝ) (q : ℤ) :
    stabilityEigenvalue N ε a 0 q = 0 := by
  simp only [stabilityEigenvalue_def, add_zero, sub_zero, add_self_div_two, sub_self, mul_zero]

/-- Reflection symmetry in perturbation mode: $\lambda_{-m, q} = \lambda_{m, q}$. -/
@[simp, grind =] theorem stabilityEigenvalue_neg_mode (N : ℕ) (ε : ℝ) (a : Fin N → ℝ)
    (m q : ℤ) :
    stabilityEigenvalue N ε a (-m) q = stabilityEigenvalue N ε a m q := by
  simp only [stabilityEigenvalue_def, ← sub_eq_add_neg, sub_neg_eq_add, add_comm]

/-- Pairing of counter-propagating $q$-states: $\lambda_{m, -q} = \lambda_{m, q}$ for all
$m, q \in \mathbb{Z}$. -/
@[simp, grind =] theorem stabilityEigenvalue_neg_q (N : ℕ) (ε : ℝ) (a : Fin N → ℝ)
    (m q : ℤ) :
    stabilityEigenvalue N ε a m (-q) = stabilityEigenvalue N ε a m q := by
  simp only [stabilityEigenvalue_def]
  have hcos_even : ∀ z : ℤ,
      ∑ r : Fin N, a r * Real.cos (2 * Real.pi * ((-z : ℤ) : ℝ) * (r : ℝ) / (N : ℝ)) =
        ∑ r : Fin N, a r * Real.cos (2 * Real.pi * (z : ℝ) * (r : ℝ) / (N : ℝ)) := by
    intro z
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    congr 1
    have hang : 2 * Real.pi * ((-z : ℤ) : ℝ) * (r : ℝ) / (N : ℝ) =
        -(2 * Real.pi * (z : ℝ) * (r : ℝ) / (N : ℝ)) := by push_cast; ring
    rw [hang, Real.cos_neg]
  have h1 : -q + m = -(q - m) := by ring
  have h2 : -q - m = -(q + m) := by ring
  rw [h1, h2, hcos_even (q - m), hcos_even (q + m), hcos_even q, add_comm]

/-- Linear stability predicate for the $q$-state on a symmetric row-circulant Kuramoto network:
$\lambda_{m,q} < 0$ for every nonzero Fourier mode $m \in \{1, \dots, N-1\}$. -/
def IsQStateLinearlyStable (N : ℕ) [NeZero N] (ε : ℝ) (a : Fin N → ℝ) (q : ℤ) : Prop :=
  ∀ m : Fin N, m ≠ 0 → stabilityEigenvalue N ε a m q < 0

theorem isQStateLinearlyStable_def (N : ℕ) [NeZero N] (ε : ℝ) (a : Fin N → ℝ) (q : ℤ) :
    IsQStateLinearlyStable N ε a q =
      (∀ m : Fin N, m ≠ 0 → stabilityEigenvalue N ε a m q < 0) := rfl

@[simp, grind =] theorem isQStateLinearlyStable_iff {N : ℕ} [NeZero N] {ε : ℝ}
    {a : Fin N → ℝ} {q : ℤ} :
    IsQStateLinearlyStable N ε a q ↔ ∀ m : Fin N, m ≠ 0 → stabilityEigenvalue N ε a m q < 0 :=
  Iff.rfl

/-- Counter-propagating $q$-states ($q$ and $-q$) have identical linear stability. -/
theorem isQStateLinearlyStable_neg (N : ℕ) [NeZero N] (ε : ℝ)
    (a : Fin N → ℝ) (q : ℤ) :
    IsQStateLinearlyStable N ε a (-q) ↔ IsQStateLinearlyStable N ε a q := by
  simp only [isQStateLinearlyStable_iff, stabilityEigenvalue_neg_q]

/-- With zero coupling ($\varepsilon = 0$) and $N \ge 2$, no $q$-state is linearly stable. -/
theorem not_isQStateLinearlyStable_zero_coupling (N : ℕ) [NeZero N] (hN : 2 ≤ N)
    (a : Fin N → ℝ) (q : ℤ) :
    ¬ IsQStateLinearlyStable N 0 a q := by
  rw [isQStateLinearlyStable_iff, not_forall]
  refine ⟨⟨1, by omega⟩, ?_⟩
  simp [Fin.ext_iff, stabilityEigenvalue_def]

/-! ### Section 4: Complex-Valued Operator Eigenvalue Stability Formula -/

/-- Real part $\gamma_z = \mathrm{Re}(\varphi_z) = \varepsilon \sum_{r=0}^{N-1} a_r
\cos(2\pi z r / N + \psi_r)$ of the $z$-th eigenvalue of the complex aggregated matrix
$\bm{K} = \varepsilon e^{-\mathrm{i}\bm{\phi}} \circ \bm{A}$. -/
noncomputable def cdtModeRealEigval (N : ℕ) (ε : ℝ) (a ψ : Fin N → ℝ) (z : ℤ) : ℝ :=
  ε * ∑ r : Fin N, a r * Real.cos (2 * Real.pi * (z : ℝ) * (r : ℝ) / (N : ℝ) + ψ r)

theorem cdtModeRealEigval_def (N : ℕ) (ε : ℝ) (a ψ : Fin N → ℝ) (z : ℤ) :
    cdtModeRealEigval N ε a ψ z =
      ε * ∑ r : Fin N, a r * Real.cos (2 * Real.pi * (z : ℝ) * (r : ℝ) / (N : ℝ) + ψ r) := rfl

/-- `cdtModeRealEigval` is $N$-periodic in the integer mode index $z$. -/
theorem cdtModeRealEigval_add_mul (N : ℕ) (ε : ℝ) (a ψ : Fin N → ℝ) (z k : ℤ) :
    cdtModeRealEigval N ε a ψ (z + k * (N : ℤ)) = cdtModeRealEigval N ε a ψ z := by
  by_cases hN : N = 0
  · subst hN; simp only [cdtModeRealEigval_def, Finset.univ_eq_empty, Finset.sum_empty, mul_zero]
  · have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
    simp only [cdtModeRealEigval_def]
    congr 1
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    congr 1
    have hang : 2 * Real.pi * ((z + k * (N : ℤ) : ℤ) : ℝ) * (r : ℝ) / (N : ℝ) + ψ r =
        (2 * Real.pi * (z : ℝ) * (r : ℝ) / (N : ℝ) + ψ r) +
          ((k * (r : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by
      push_cast; field_simp [hNne]; ring
    rw [hang, Real.cos_add_int_mul_two_pi]

/-- For $N \neq 0$ and $j : \mathrm{Fin}\,N$, `cdtModeRealEigval N ε a ψ j` equals the real part
of `Matrix.CirculantFourier.circulantEigval (kuramotoAggGen N ε a ψ) j`. -/
theorem cdtModeRealEigval_eq_re_circulantEigval {N : ℕ} (ε : ℝ) (a ψ : Fin N → ℝ) (j : Fin N) :
    cdtModeRealEigval N ε a ψ j =
      (Matrix.CirculantFourier.circulantEigval (kuramotoAggGen N ε a ψ) j).re := by
  rw [cdtModeRealEigval_def, re_circulantEigval_kuramotoAggGen, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [← mul_assoc]
  congr 1
  simp only [Int.cast_natCast]
  have hang : -2 * Real.pi * (j : ℝ) * (r : ℝ) / (N : ℝ) - ψ r =
      -(2 * Real.pi * (j : ℝ) * (r : ℝ) / (N : ℝ) + ψ r) := by ring
  rw [hang, Real.cos_neg]

/-- Operator-based linear stability eigenvalue
$\lambda_{m,q}^{\mathrm{CDT}} = \frac{\gamma_{q+m} + \gamma_{q-m}}{2} - \gamma_q$
expressed directly in terms of $\gamma_j = \mathrm{Re}(\varphi_j)$ of $\bm{K}$. -/
noncomputable def cdtStabilityEigenvalue (N : ℕ) (ε : ℝ) (a ψ : Fin N → ℝ) (m q : ℤ) : ℝ :=
  (cdtModeRealEigval N ε a ψ (q + m) + cdtModeRealEigval N ε a ψ (q - m)) / 2 -
    cdtModeRealEigval N ε a ψ q

theorem cdtStabilityEigenvalue_def (N : ℕ) (ε : ℝ) (a ψ : Fin N → ℝ) (m q : ℤ) :
    cdtStabilityEigenvalue N ε a ψ m q =
      (cdtModeRealEigval N ε a ψ (q + m) + cdtModeRealEigval N ε a ψ (q - m)) / 2 -
        cdtModeRealEigval N ε a ψ q := rfl

@[simp, grind =] theorem cdtStabilityEigenvalue_zero_mode (N : ℕ) (ε : ℝ) (a ψ : Fin N → ℝ)
    (q : ℤ) :
    cdtStabilityEigenvalue N ε a ψ 0 q = 0 := by
  simp only [cdtStabilityEigenvalue_def, add_zero, sub_zero, add_self_div_two, sub_self]

@[simp, grind =] theorem cdtStabilityEigenvalue_neg_mode (N : ℕ) (ε : ℝ) (a ψ : Fin N → ℝ)
    (m q : ℤ) :
    cdtStabilityEigenvalue N ε a ψ (-m) q = cdtStabilityEigenvalue N ε a ψ m q := by
  simp only [cdtStabilityEigenvalue_def, ← sub_eq_add_neg, sub_neg_eq_add, add_comm]

/-- **Equivalence of operator and Jacobian linear stability eigenvalues**: when $\psi = 0$,
`cdtStabilityEigenvalue N ε a 0 m q` coincides identically with `stabilityEigenvalue N ε a m q`. -/
theorem cdtStabilityEigenvalue_eq_stabilityEigenvalue_of_zero_lag (N : ℕ) (ε : ℝ)
    (a : Fin N → ℝ) (m q : ℤ) :
    cdtStabilityEigenvalue N ε a 0 m q = stabilityEigenvalue N ε a m q := by
  simp only [cdtStabilityEigenvalue_def, cdtModeRealEigval_def, stabilityEigenvalue_def,
    Pi.zero_apply, add_zero]
  ring

/-- Linear stability predicate for $q$-states under the operator eigenvalue criterion
$\lambda_{m,q}^{\mathrm{CDT}} < 0$ for all $m \in \{1, \dots, N-1\}$. -/
def IsCdtQStateLinearlyStable (N : ℕ) [NeZero N] (ε : ℝ) (a ψ : Fin N → ℝ) (q : ℤ) : Prop :=
  ∀ m : Fin N, m ≠ 0 → cdtStabilityEigenvalue N ε a ψ m q < 0

theorem isCdtQStateLinearlyStable_def (N : ℕ) [NeZero N] (ε : ℝ) (a ψ : Fin N → ℝ) (q : ℤ) :
    IsCdtQStateLinearlyStable N ε a ψ q =
      (∀ m : Fin N, m ≠ 0 → cdtStabilityEigenvalue N ε a ψ m q < 0) := rfl

@[simp, grind =] theorem isCdtQStateLinearlyStable_iff {N : ℕ} [NeZero N] {ε : ℝ}
    {a ψ : Fin N → ℝ} {q : ℤ} :
    IsCdtQStateLinearlyStable N ε a ψ q ↔
      ∀ m : Fin N, m ≠ 0 → cdtStabilityEigenvalue N ε a ψ m q < 0 := Iff.rfl

theorem isCdtQStateLinearlyStable_zero_lag (N : ℕ) [NeZero N] (ε : ℝ)
    (a : Fin N → ℝ) (q : ℤ) :
    IsCdtQStateLinearlyStable N ε a 0 q ↔ IsQStateLinearlyStable N ε a q := by
  simp only [isCdtQStateLinearlyStable_iff, isQStateLinearlyStable_iff,
    cdtStabilityEigenvalue_eq_stabilityEigenvalue_of_zero_lag]

/-- **Largest-eigenvalue nonpositive-spectrum bound**: if $q$ maximizes
$\gamma_r = \mathrm{Re}(\varphi_r)$ over all modes $r \in \mathbb{Z}$, then
$\lambda_{m,q}^{\mathrm{CDT}} \le 0$ for every $m \in \mathbb{Z}$. -/
theorem cdtStabilityEigenvalue_le_zero_of_isMax (N : ℕ) (ε : ℝ) (a ψ : Fin N → ℝ) {q : ℤ}
    (hmax : ∀ r : ℤ, cdtModeRealEigval N ε a ψ r ≤ cdtModeRealEigval N ε a ψ q) (m : ℤ) :
    cdtStabilityEigenvalue N ε a ψ m q ≤ 0 := by
  rw [cdtStabilityEigenvalue_def]
  have h1 := hmax (q + m)
  have h2 := hmax (q - m)
  linarith

/-- **Unique-maximizer strict linear stability**: if $q$ strictly maximizes
$\gamma_r = \mathrm{Re}(\varphi_r)$ among all modes $r \not\equiv q \pmod N$, then
`IsCdtQStateLinearlyStable N ε a ψ q` holds. -/
theorem isCdtQStateLinearlyStable_of_strictMax {N : ℕ} [NeZero N] (ε : ℝ) (a ψ : Fin N → ℝ)
    {q : ℤ}
    (hmax : ∀ r : ℤ, ¬ ((N : ℤ) ∣ (r - q)) →
      cdtModeRealEigval N ε a ψ r < cdtModeRealEigval N ε a ψ q) :
    IsCdtQStateLinearlyStable N ε a ψ q := by
  intro m hm
  have hm_ndvd : ¬ ((N : ℤ) ∣ (m : ℤ)) := by
    rintro ⟨k, hk⟩
    apply hm
    ext
    simp only [Fin.val_zero]
    have hlt : (m : ℤ) < (N : ℤ) := Int.ofNat_lt.mpr m.isLt
    have hnonneg : (0 : ℤ) ≤ (m : ℤ) := Nat.cast_nonneg _
    have hNpos : (0 : ℤ) < (N : ℤ) := Int.ofNat_lt.mpr (NeZero.pos N)
    have hk0 : k = 0 := by nlinarith
    subst hk0
    omega
  have hndvd1 : ¬ ((N : ℤ) ∣ ((q + (m : ℤ)) - q)) := by
    simpa only [add_sub_cancel_left] using hm_ndvd
  have hndvd2 : ¬ ((N : ℤ) ∣ ((q - (m : ℤ)) - q)) := by
    rw [show (q - (m : ℤ)) - q = -(m : ℤ) by ring, dvd_neg]
    exact hm_ndvd
  rw [cdtStabilityEigenvalue_def]
  have h1 := hmax (q + (m : ℤ)) hndvd1
  have h2 := hmax (q - (m : ℤ)) hndvd2
  linarith

end Papers.arxiv_2504_06377
