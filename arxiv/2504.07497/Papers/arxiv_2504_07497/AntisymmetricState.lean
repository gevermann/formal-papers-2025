module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Agerskov, K. Splittorff, "Quantum
   Determinant Estimation", arXiv:2504.07497, https://arxiv.org/abs/2504.07497. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Foundations.Quantum.Measurement
public import CslibFrontier.Foundations.Quantum.TensorPower
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Factorial.Cast
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Completely Antisymmetric State and Determinant Eigenstate Identity

This module formalizes the central linear-algebraic identity of *Quantum Determinant Estimation*
(`arXiv:2504.07497`, Sections 2 and 4 and Appendix A, `main.tex` lines 128–137, 223–241, and
380–397): for any $N \times N$ complex matrix $A$, the $N$-fold tensor power $A^{\otimes N}$ acts
on the normalized completely antisymmetric state
$$|\mathrm{ASYM}\rangle = \frac{1}{\sqrt{N!}} \sum_{\sigma \in S_N} \mathrm{sgn}(\sigma)
  |\sigma(1), \dots, \sigma(N)\rangle \in (\mathbb{C}^N)^{\otimes N}$$
by scalar multiplication by $\det(A)$.

## Main definitions

* `Papers.arxiv_2504_07497.tensorPowerMatrix`: the $N$-fold tensor power $A^{\otimes N}$ as a
  matrix on `Fin N → Fin N`.
* `Papers.arxiv_2504_07497.tensorPowerUnitary`: $U^{\otimes N}$ in the unitary group for
  $U \in U(N)$.
* `Papers.arxiv_2504_07497.tensorPowerVec`: the product state $|v_1, \dots, v_N\rangle$.
* `Papers.arxiv_2504_07497.leviCivita`: the Levi-Civita symbol $\epsilon_{i_1 \dots i_N}$.
* `Papers.arxiv_2504_07497.unnormAsymState`, `Papers.arxiv_2504_07497.asymState`: the
  unnormalized and unit-norm completely antisymmetric states (Eq. `(ASYM)`).
* `Papers.arxiv_2504_07497.asymStateOfBasis`: the completely antisymmetric state built from an
  arbitrary orthonormal basis obtained via $V \in U(N)$.
* `Papers.arxiv_2504_07497.IsCompletelyAntisymmetric`: total antisymmetry under $S_N$.

## Main results

* `Papers.arxiv_2504_07497.det_eq_sum_leviCivita`: Eq. `(Eq:Determinant1)` (`main.tex:390`).
* `Papers.arxiv_2504_07497.sum_leviCivita_mul_prod_eq_det_mul_leviCivita`: Eq. `(Eq:Determinant2)`
  (`main.tex:394`).
* `Papers.arxiv_2504_07497.tensorPowerMatrix_mulVec_unnormAsymState` and
  `Papers.arxiv_2504_07497.sum_sign_tensorPowerVec_mulVec_ket`: Eqs. `(detU-identity)` and
  `(detA-identity)` (`main.tex:131,386`).
* `Papers.arxiv_2504_07497.tensorPowerMatrix_mulVec_asymState` and
  `Papers.arxiv_2504_07497.tensorPowerUnitary_asymState`: Eq. `(detU-identity-as-ev-eq)`
  (`main.tex:226`).
* `Papers.arxiv_2504_07497.asymStateOfBasis_eq_det_smul`,
  `Papers.arxiv_2504_07497.asymStateOfBasis_projector_eq`, and
  `Papers.arxiv_2504_07497.eq_smul_asymState_of_isCompletelyAntisymmetric`: basis independence
  and uniqueness (up to global phase) of $|\mathrm{ASYM}\rangle$ (Section 4, `main.tex:228`).
-/

public section

namespace Papers.arxiv_2504_07497

open Matrix Finset
open scoped BigOperators

/-! ### Tensor powers of matrices and product vectors -/

/-- The `N`-fold tensor power `A^{⊗ N}` acting on the `N`-qudit computational basis
`Fin N → Fin N`, with entries `(A^{⊗ N})_{u, w} = ∏ k, A (u k) (w k)`. -/
noncomputable def tensorPowerMatrix {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Fin N → Fin N) (Fin N → Fin N) ℂ :=
  Matrix.of fun u w ↦ ∏ k : Fin N, A (u k) (w k)

/-- Entrywise formula for `tensorPowerMatrix A`. -/
theorem tensorPowerMatrix_apply {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (u w : Fin N → Fin N) :
    tensorPowerMatrix A u w = ∏ k : Fin N, A (u k) (w k) := by
  rfl

/-- Bridge to `Cslib.Quantum.tensorPowerApply`: multiplying a vector by `tensorPowerMatrix A`
agrees with `Cslib.Quantum.tensorPowerApply A`. -/
theorem tensorPowerApply_eq_mulVec {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ)
    (Φ : (Fin N → Fin N) → ℂ) :
    Cslib.Quantum.tensorPowerApply A Φ = tensorPowerMatrix A *ᵥ Φ := by
  funext u
  simp only [Cslib.Quantum.tensorPowerApply, mulVec, dotProduct, tensorPowerMatrix_apply]
  exact sum_congr rfl fun w _ ↦ mul_comm _ _

/-- The `N`-fold tensor power of the identity matrix is the identity matrix. -/
@[simp]
theorem tensorPowerMatrix_one (N : ℕ) :
    tensorPowerMatrix (1 : Matrix (Fin N) (Fin N) ℂ) = 1 := by
  ext u w
  simp only [tensorPowerMatrix_apply, Matrix.one_apply]
  by_cases h : u = w
  · subst h
    simp
  · simp only [h, ↓reduceIte]
    have hex : ∃ k : Fin N, u k ≠ w k := by
      by_contra hall
      push Not at hall
      exact h (funext hall)
    obtain ⟨k, hk⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp only [hk, ↓reduceIte])

/-- Tensor power is multiplicative: `(A * B)^{⊗ N} = A^{⊗ N} * B^{⊗ N}`. -/
theorem tensorPowerMatrix_mul {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) :
    tensorPowerMatrix (A * B) = tensorPowerMatrix A * tensorPowerMatrix B := by
  ext u w
  simp only [tensorPowerMatrix_apply, Matrix.mul_apply]
  have h : (∏ k : Fin N, ∑ v : Fin N, A (u k) v * B v (w k)) =
      ∑ f : Fin N → Fin N, ∏ k : Fin N, (A (u k) (f k) * B (f k) (w k)) :=
    Fintype.prod_sum fun k v ↦ A (u k) v * B v (w k)
  rw [h]
  exact sum_congr rfl fun f _ ↦ Finset.prod_mul_distrib

/-- Tensor power commutes with natural powers: `(A ^ m)^{⊗ N} = (A^{⊗ N}) ^ m`. -/
theorem tensorPowerMatrix_pow {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (m : ℕ) :
    tensorPowerMatrix (A ^ m) = (tensorPowerMatrix A) ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, pow_succ, tensorPowerMatrix_mul, ih]

/-- Tensor power commutes with conjugate transpose: `(A^{⊗ N})ᴴ = (Aᴴ)^{⊗ N}`. -/
theorem tensorPowerMatrix_conjTranspose {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    (tensorPowerMatrix A)ᴴ = tensorPowerMatrix Aᴴ := by
  ext u w
  simp only [conjTranspose_apply, tensorPowerMatrix_apply, Complex.star_def, map_prod]

/-- The `N`-fold tensor power of a unitary matrix is unitary. -/
theorem tensorPowerMatrix_mem_unitaryGroup {N : ℕ} {U : Matrix (Fin N) (Fin N) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ) :
    tensorPowerMatrix U ∈ Matrix.unitaryGroup (Fin N → Fin N) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, tensorPowerMatrix_conjTranspose,
    ← tensorPowerMatrix_mul, ← Matrix.star_eq_conjTranspose,
    Matrix.mem_unitaryGroup_iff.mp hU, tensorPowerMatrix_one]

/-- The `N`-fold tensor power `U^{⊗ N}` as an element of `Matrix.unitaryGroup (Fin N → Fin N) ℂ`. -/
noncomputable def tensorPowerUnitary {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ) :
    Matrix.unitaryGroup (Fin N → Fin N) ℂ :=
  ⟨tensorPowerMatrix (U : Matrix (Fin N) (Fin N) ℂ), tensorPowerMatrix_mem_unitaryGroup U.2⟩

/-- Coercion of `tensorPowerUnitary U` to a matrix is `tensorPowerMatrix U`. -/
theorem coe_tensorPowerUnitary {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ) :
    (tensorPowerUnitary U : Matrix (Fin N → Fin N) (Fin N → Fin N) ℂ) =
      tensorPowerMatrix (U : Matrix (Fin N) (Fin N) ℂ) := by
  rfl

/-- `tensorPowerUnitary` preserves the identity. -/
@[simp]
theorem tensorPowerUnitary_one (N : ℕ) :
    tensorPowerUnitary (1 : Matrix.unitaryGroup (Fin N) ℂ) = 1 :=
  Subtype.ext (tensorPowerMatrix_one N)

/-- `tensorPowerUnitary` is multiplicative. -/
theorem tensorPowerUnitary_mul {N : ℕ} (U V : Matrix.unitaryGroup (Fin N) ℂ) :
    tensorPowerUnitary (U * V) = tensorPowerUnitary U * tensorPowerUnitary V :=
  Subtype.ext (tensorPowerMatrix_mul U.1 V.1)

/-- `tensorPowerUnitary` commutes with natural powers. -/
theorem tensorPowerUnitary_pow {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ) (m : ℕ) :
    tensorPowerUnitary (U ^ m) = (tensorPowerUnitary U) ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, pow_succ, tensorPowerUnitary_mul, ih]

/-- The `N`-fold tensor product vector `|v_0, ..., v_{N-1}⟩ ∈ (ℂ^N)^{⊗ N}` with amplitudes
`∏ k, (v k).ofLp (u k)`. -/
noncomputable def tensorPowerVec {N : ℕ} (v : Fin N → EuclideanSpace ℂ (Fin N)) :
    EuclideanSpace ℂ (Fin N → Fin N) :=
  WithLp.toLp 2 fun u ↦ ∏ k : Fin N, (v k).ofLp (u k)

/-- Coordinate formula for `tensorPowerVec v`. -/
theorem tensorPowerVec_apply {N : ℕ} (v : Fin N → EuclideanSpace ℂ (Fin N)) (u : Fin N → Fin N) :
    (tensorPowerVec v).ofLp u = ∏ k : Fin N, (v k).ofLp (u k) := by
  rfl

/-- The tensor product of computational basis kets `|w 0⟩, ..., |w (N-1)⟩` is the product basis
ket `|w⟩`. -/
theorem tensorPowerVec_ket {N : ℕ} (w : Fin N → Fin N) :
    tensorPowerVec (fun k ↦ Cslib.Quantum.ket (w k)) = Cslib.Quantum.ket w := by
  ext u
  rw [tensorPowerVec_apply, Cslib.Quantum.ket_apply]
  by_cases h : u = w
  · subst h
    simp
  · simp only [h, ↓reduceIte]
    have hex : ∃ k : Fin N, u k ≠ w k := by
      by_contra hall
      push Not at hall
      exact h (funext hall)
    obtain ⟨k, hk⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])

/-- `A^{⊗ N}` acts componentwise on product states:
`A^{⊗ N} |v_0, ..., v_{N-1}⟩ = |A v_0, ..., A v_{N-1}⟩`. -/
theorem tensorPowerMatrix_mulVec_tensorPowerVec {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ)
    (v : Fin N → EuclideanSpace ℂ (Fin N)) :
    tensorPowerMatrix A *ᵥ (tensorPowerVec v).ofLp =
      (tensorPowerVec fun k ↦ WithLp.toLp 2 (A *ᵥ (v k).ofLp)).ofLp := by
  funext u
  simp only [mulVec, dotProduct, tensorPowerMatrix_apply, tensorPowerVec_apply]
  have h : (∏ k : Fin N, ∑ j : Fin N, A (u k) j * (v k).ofLp j) =
      ∑ w : Fin N → Fin N, ∏ k : Fin N, (A (u k) (w k) * (v k).ofLp (w k)) :=
    Fintype.prod_sum fun k j ↦ A (u k) j * (v k).ofLp j
  rw [h]
  exact sum_congr rfl fun w _ ↦ Finset.prod_mul_distrib.symm

/-! ### The Levi-Civita symbol and completely antisymmetric state -/

/-- The Levi-Civita symbol `ε_{w(0) ... w(N-1)}`: equals `sgn(σ)` if `w` is a permutation `σ` of
`Fin N`, and `0` if `w` is not bijective. -/
noncomputable def leviCivita {N : ℕ} (w : Fin N → Fin N) : ℂ :=
  if h : Function.Bijective w then ((Equiv.Perm.sign (Equiv.ofBijective w h) : ℤ) : ℂ) else 0

/-- On a permutation `σ ∈ S_N`, the Levi-Civita symbol equals `sgn(σ)`. -/
theorem leviCivita_perm {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    leviCivita (fun k ↦ σ k) = ((Equiv.Perm.sign σ : ℤ) : ℂ) := by
  have hbij : Function.Bijective (fun k ↦ σ k) := σ.bijective
  simp only [leviCivita, hbij, ↓reduceDIte]
  have h : Equiv.ofBijective (fun k ↦ σ k) hbij = σ := by
    ext k
    rfl
  rw [h]

/-- On a non-bijective index tuple, the Levi-Civita symbol vanishes. -/
theorem leviCivita_eq_zero_of_not_bijective {N : ℕ} {w : Fin N → Fin N}
    (h : ¬ Function.Bijective w) : leviCivita w = 0 := by
  simp only [leviCivita, h, ↓reduceDIte]

/-- Right-composing an index tuple with a permutation multiplies `leviCivita` by `sgn(τ)`. -/
theorem leviCivita_comp_perm {N : ℕ} (w : Fin N → Fin N) (τ : Equiv.Perm (Fin N)) :
    leviCivita (w ∘ τ) = ((Equiv.Perm.sign τ : ℤ) : ℂ) * leviCivita w := by
  by_cases hw : Function.Bijective w
  · have hcomp : Function.Bijective (w ∘ τ) := hw.comp τ.bijective
    have heq : Equiv.ofBijective (w ∘ τ) hcomp = τ.trans (Equiv.ofBijective w hw) := by
      ext k
      rfl
    simp only [leviCivita, hcomp, hw, ↓reduceDIte]
    rw [heq,
      show (τ.trans (Equiv.ofBijective w hw) : Equiv.Perm (Fin N)) =
        Equiv.ofBijective w hw * τ from rfl,
      map_mul, Units.val_mul, Int.cast_mul, mul_comm]
  · have hcomp : ¬ Function.Bijective (w ∘ τ) := by
      intro h
      have h1 : Function.Bijective ((w ∘ τ) ∘ τ.symm) := h.comp τ.symm.bijective
      have h2 : (w ∘ τ) ∘ τ.symm = w := by
        funext k
        simp
      rw [h2] at h1
      exact hw h1
    rw [leviCivita_eq_zero_of_not_bijective hcomp, leviCivita_eq_zero_of_not_bijective hw, mul_zero]

/-- Left-composing an index tuple with a permutation multiplies `leviCivita` by `sgn(τ)`. -/
theorem leviCivita_perm_comp {N : ℕ} (τ : Equiv.Perm (Fin N)) (w : Fin N → Fin N) :
    leviCivita (τ ∘ w) = ((Equiv.Perm.sign τ : ℤ) : ℂ) * leviCivita w := by
  by_cases hw : Function.Bijective w
  · have hcomp : Function.Bijective (τ ∘ w) := τ.bijective.comp hw
    have heq : Equiv.ofBijective (τ ∘ w) hcomp = (Equiv.ofBijective w hw).trans τ := by
      ext k
      rfl
    simp only [leviCivita, hcomp, hw, ↓reduceDIte]
    rw [heq,
      show ((Equiv.ofBijective w hw).trans τ : Equiv.Perm (Fin N)) =
        τ * Equiv.ofBijective w hw from rfl,
      map_mul, Units.val_mul, Int.cast_mul]
  · have hcomp : ¬ Function.Bijective (τ ∘ w) := by
      intro h
      have h1 : Function.Bijective (τ.symm ∘ (τ ∘ w)) := τ.symm.bijective.comp h
      have h2 : τ.symm ∘ (τ ∘ w) = w := by
        funext k
        simp
      rw [h2] at h1
      exact hw h1
    rw [leviCivita_eq_zero_of_not_bijective hcomp, leviCivita_eq_zero_of_not_bijective hw, mul_zero]

/-- The squared norm of `leviCivita w` is `1` on permutations and `0` otherwise. -/
theorem norm_sq_leviCivita {N : ℕ} (w : Fin N → Fin N) :
    ‖leviCivita w‖ ^ 2 = if Function.Bijective w then 1 else 0 := by
  by_cases hw : Function.Bijective w
  · simp only [hw, ↓reduceIte, leviCivita, ↓reduceDIte]
    rcases Int.units_eq_one_or (Equiv.Perm.sign (Equiv.ofBijective w hw)) with h | h <;>
      simp [h]
  · simp only [hw, ↓reduceIte, leviCivita_eq_zero_of_not_bijective hw, norm_zero,
      zero_pow two_ne_zero]

/-- The unnormalized completely antisymmetric state
`∑ σ ∈ S_N, sgn(σ) |σ(1), ..., σ(N)⟩ ∈ (ℂ^N)^{⊗ N}` (`main.tex` lines 131, 226, 386). -/
noncomputable def unnormAsymState (N : ℕ) : EuclideanSpace ℂ (Fin N → Fin N) :=
  ∑ σ : Equiv.Perm (Fin N), ((Equiv.Perm.sign σ : ℤ) : ℂ) • Cslib.Quantum.ket (fun k ↦ σ k)

/-- The amplitudes of `unnormAsymState N` are given by the Levi-Civita symbol. -/
theorem unnormAsymState_apply (N : ℕ) (w : Fin N → Fin N) :
    (unnormAsymState N).ofLp w = leviCivita w := by
  simp only [unnormAsymState, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
    Cslib.Quantum.ket_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases hw : Function.Bijective w
  · let σ₀ : Equiv.Perm (Fin N) := Equiv.ofBijective w hw
    rw [Finset.sum_eq_single σ₀]
    · have h1 : w = (fun k ↦ σ₀ k) := rfl
      simp only [h1, ↓reduceIte]
      exact (leviCivita_perm σ₀).symm
    · intro σ _ hne
      have hne' : w ≠ (fun k ↦ σ k) := by
        intro heq
        apply hne
        ext k
        exact congrArg Fin.val (congrFun heq k).symm
      simp only [hne', ↓reduceIte]
    · intro hnot
      exact (hnot (Finset.mem_univ σ₀)).elim
  · rw [leviCivita_eq_zero_of_not_bijective hw]
    refine Finset.sum_eq_zero fun σ _ ↦ ?_
    have hne : w ≠ (fun k ↦ σ k) := fun heq ↦ hw (heq ▸ σ.bijective)
    simp only [hne, ↓reduceIte]

/-- The squared norm of the unnormalized antisymmetric state is `N!`. -/
theorem norm_sq_unnormAsymState (N : ℕ) :
    ‖unnormAsymState N‖ ^ 2 = (Nat.factorial N : ℝ) := by
  classical
  rw [EuclideanSpace.norm_sq_eq]
  have h1 : (∑ w : Fin N → Fin N, ‖(unnormAsymState N).ofLp w‖ ^ 2) =
      ∑ w : Fin N → Fin N, if Function.Bijective w then (1 : ℝ) else 0 :=
    sum_congr rfl fun w _ ↦ by rw [unnormAsymState_apply, norm_sq_leviCivita]
  rw [h1, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hcard : (Finset.univ.filter fun w : Fin N → Fin N ↦ Function.Bijective w).card =
      Fintype.card (Equiv.Perm (Fin N)) := by
    refine Finset.card_bij (fun w hw ↦ Equiv.ofBijective w (Finset.mem_filter.mp hw).2)
      (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
    · intro w₁ hw₁ w₂ hw₂ heq
      funext k
      exact congrFun (congrArg DFunLike.coe heq) k
    · intro σ _
      exact ⟨fun k ↦ σ k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ.bijective⟩, by ext k; rfl⟩
  rw [hcard, Fintype.card_perm, Fintype.card_fin]

/-- The norm of `unnormAsymState N` is `√(N!)`. -/
theorem norm_unnormAsymState (N : ℕ) :
    ‖unnormAsymState N‖ = Real.sqrt (Nat.factorial N) := by
  have h := norm_sq_unnormAsymState N
  rw [← Real.sq_sqrt (Nat.cast_nonneg (Nat.factorial N))] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp h

/-- The normalized completely antisymmetric state `|ASYM⟩ = (1 / √(N!)) ∑ σ, sgn(σ) |σ(1),...,σ(N)⟩`
(`main.tex` Eq. `(ASYM)`, line 240). -/
noncomputable def asymState (N : ℕ) : EuclideanSpace ℂ (Fin N → Fin N) :=
  (((Real.sqrt (Nat.factorial N))⁻¹ : ℝ) : ℂ) • unnormAsymState N

/-- Entrywise amplitudes of `|ASYM⟩`. -/
theorem asymState_apply (N : ℕ) (w : Fin N → Fin N) :
    (asymState N).ofLp w = (((Real.sqrt (Nat.factorial N))⁻¹ : ℝ) : ℂ) * leviCivita w := by
  simp only [asymState, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, unnormAsymState_apply]

/-- `|ASYM⟩` is a unit quantum state for every `N : ℕ`. -/
@[simp]
theorem norm_asymState (N : ℕ) : ‖asymState N‖ = 1 := by
  rw [asymState, norm_smul, Complex.norm_real, Real.norm_eq_abs, norm_unnormAsymState,
    abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
  have hpos : (0 : ℝ) < Real.sqrt (Nat.factorial N) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos N))
  exact inv_mul_cancel₀ hpos.ne'

/-- `|ASYM⟩` is nonzero for every `N : ℕ`. -/
theorem asymState_ne_zero (N : ℕ) : asymState N ≠ 0 := by
  intro h
  have h1 := norm_asymState N
  rw [h, norm_zero] at h1
  norm_num at h1

/-! ### Appendix A: Levi-Civita determinant identities and eigenstate equation -/

/-- Summing any function weighted by `leviCivita` over all tuples `Fin N → Fin N` reduces to a sum
over permutations `Equiv.Perm (Fin N)`. -/
theorem sum_leviCivita_mul {N : ℕ} (f : (Fin N → Fin N) → ℂ) :
    ∑ w : Fin N → Fin N, leviCivita w * f w =
      ∑ σ : Equiv.Perm (Fin N), ((Equiv.Perm.sign σ : ℤ) : ℂ) * f (fun k ↦ σ k) := by
  classical
  have hsub : (∑ w : Fin N → Fin N, leviCivita w * f w) =
      ∑ w ∈ Finset.univ.filter (fun w : Fin N → Fin N ↦ Function.Bijective w),
        leviCivita w * f w := by
    rw [Finset.sum_filter]
    refine sum_congr rfl fun w _ ↦ ?_
    by_cases hw : Function.Bijective w
    · simp only [hw, ↓reduceIte]
    · simp only [hw, ↓reduceIte, leviCivita_eq_zero_of_not_bijective hw, zero_mul]
  rw [hsub]
  refine Finset.sum_bij (fun w hw ↦ Equiv.ofBijective w (Finset.mem_filter.mp hw).2)
    (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
  · intro w₁ hw₁ w₂ hw₂ heq
    funext k
    exact congrFun (congrArg DFunLike.coe heq) k
  · intro σ _
    exact ⟨fun k ↦ σ k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ.bijective⟩, by ext k; rfl⟩
  · intro w hw
    have hbw : Function.Bijective w := (Finset.mem_filter.mp hw).2
    have hfn : (fun k ↦ Equiv.ofBijective w hbw k) = w := rfl
    rw [hfn]
    simp only [leviCivita, hbw, ↓reduceDIte]

/-- **Appendix A, Eq. `(Eq:Determinant1)` (`main.tex:390`)**:
`∑_{i_1,...,i_N} ε_{i_1...i_N} A_{1, i_1} ⋯ A_{N, i_N} = det(A)`. -/
theorem det_eq_sum_leviCivita {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    ∑ w : Fin N → Fin N, leviCivita w * ∏ k : Fin N, A k (w k) = A.det := by
  rw [sum_leviCivita_mul, ← Matrix.det_transpose, Matrix.det_apply]
  exact sum_congr rfl fun σ _ ↦ by
    simp only [transpose_apply, Units.smul_def, zsmul_eq_mul]

/-- **Appendix A, Eq. `(Eq:Determinant2)` (`main.tex:394`)**:
`∑_{i_1,...,i_N} ε_{i_1...i_N} A_{j_1, i_1} ⋯ A_{j_N, i_N} = det(A) · ε_{j_1...j_N}`. -/
theorem sum_leviCivita_mul_prod_eq_det_mul_leviCivita {N : ℕ}
    (A : Matrix (Fin N) (Fin N) ℂ) (j : Fin N → Fin N) :
    ∑ w : Fin N → Fin N, leviCivita w * ∏ k : Fin N, A (j k) (w k) = A.det * leviCivita j := by
  have hsub : (∑ w : Fin N → Fin N, leviCivita w * ∏ k : Fin N, A (j k) (w k)) =
      (A.submatrix j id).det := by
    simpa [Matrix.submatrix_apply] using det_eq_sum_leviCivita (A.submatrix j id)
  rw [hsub]
  by_cases hj : Function.Bijective j
  · let τ : Equiv.Perm (Fin N) := Equiv.ofBijective j hj
    have hjeq : j = fun k ↦ τ k := rfl
    rw [hjeq, leviCivita_perm]
    have hdet : (A.submatrix (fun k ↦ τ k) id).det =
        ((Equiv.Perm.sign τ : ℤ) : ℂ) * A.det := by
      simpa [Units.smul_def, zsmul_eq_mul] using Matrix.det_permute τ A
    rw [hdet, mul_comm]
  · rw [leviCivita_eq_zero_of_not_bijective hj, mul_zero]
    have hnotinj : ¬ Function.Injective j := fun hinj ↦
      hj ((Finite.injective_iff_bijective).mp hinj)
    rw [Function.Injective] at hnotinj
    push Not at hnotinj
    obtain ⟨a, b, hab, hne⟩ := hnotinj
    exact Matrix.det_zero_of_row_eq hne (by funext k; simp [Matrix.submatrix_apply, hab])

/-- **Appendix A, Eq. `(detA-identity)` (`main.tex:386`)**:
`A^{⊗ N} (∑ σ, sgn(σ) |σ(1),...,σ(N)⟩) = det(A) · (∑ σ, sgn(σ) |σ(1),...,σ(N)⟩)`. -/
theorem tensorPowerMatrix_mulVec_unnormAsymState {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    tensorPowerMatrix A *ᵥ (unnormAsymState N).ofLp = A.det • (unnormAsymState N).ofLp := by
  funext j
  simp only [mulVec, dotProduct, tensorPowerMatrix_apply, unnormAsymState_apply, Pi.smul_apply,
    smul_eq_mul]
  rw [← sum_leviCivita_mul_prod_eq_det_mul_leviCivita A j]
  exact sum_congr rfl fun w _ ↦ mul_comm _ _

/-- **Section 2, Eq. `(detU-identity)` (`main.tex:131`) and Appendix A, Eq. `(detA-identity)`
(`main.tex:386`)** in explicit ket form:
`∑_{σ ∈ S_N} sgn(σ) |A σ(1), ..., A σ(N)⟩ = det(A) ∑_{σ ∈ S_N} sgn(σ) |σ(1), ..., σ(N)⟩`. -/
theorem sum_sign_tensorPowerVec_mulVec_ket {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    ∑ σ : Equiv.Perm (Fin N), ((Equiv.Perm.sign σ : ℤ) : ℂ) •
        tensorPowerVec (fun k ↦ WithLp.toLp 2 (A *ᵥ (Cslib.Quantum.ket (σ k)).ofLp)) =
      A.det • unnormAsymState N := by
  ext j
  have h1 : (WithLp.toLp 2 (tensorPowerMatrix A *ᵥ (unnormAsymState N).ofLp)).ofLp j =
      (A.det • unnormAsymState N).ofLp j :=
    congrFun (tensorPowerMatrix_mulVec_unnormAsymState A) j
  rw [← h1]
  simp only [unnormAsymState, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, mulVec_sum, mulVec_smul]
  refine sum_congr rfl fun σ _ ↦ ?_
  congr 1
  have hket := congrFun (tensorPowerMatrix_mulVec_tensorPowerVec A
    (fun k ↦ Cslib.Quantum.ket (σ k))) j
  rw [tensorPowerVec_ket] at hket
  exact hket.symm

/-- **Section 4, Eq. `(detU-identity-as-ev-eq)` (`main.tex:226`)** for general matrices `A`:
`|ASYM⟩` is an eigenvector of `A^{⊗ N}` with eigenvalue `det(A)`. -/
theorem tensorPowerMatrix_mulVec_asymState {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    tensorPowerMatrix A *ᵥ (asymState N).ofLp = A.det • (asymState N).ofLp := by
  rw [asymState, WithLp.ofLp_smul, mulVec_smul, tensorPowerMatrix_mulVec_unnormAsymState,
    smul_comm]

/-- For any unitary matrix `U ∈ U(N)`, `|ASYM⟩` is an eigenstate of `U^{⊗ N}` with eigenvalue
`det(U)` (`main.tex` lines 131 and 226). -/
theorem tensorPowerUnitary_asymState {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ) :
    Cslib.Quantum.unitaryEquiv (tensorPowerUnitary U) (asymState N) =
      (U : Matrix (Fin N) (Fin N) ℂ).det • asymState N := by
  ext j
  simpa only [Cslib.Quantum.unitaryEquiv_apply, coe_tensorPowerUnitary, WithLp.ofLp_smul] using
    congrFun (tensorPowerMatrix_mulVec_asymState (U : Matrix (Fin N) (Fin N) ℂ)) j

/-- Repeated application `(U^{⊗ N}) ^ m |ASYM⟩ = det(U)^m |ASYM⟩` (Table 1, `main.tex:151-152`). -/
theorem tensorPowerUnitary_pow_asymState {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ) (m : ℕ) :
    Cslib.Quantum.unitaryEquiv ((tensorPowerUnitary U) ^ m) (asymState N) =
      ((U : Matrix (Fin N) (Fin N) ℂ).det ^ m) • asymState N := by
  rw [← tensorPowerUnitary_pow, tensorPowerUnitary_asymState, SubmonoidClass.coe_pow,
    Matrix.det_pow]

/-! ### Section 4: Basis independence and uniqueness of `|ASYM⟩` -/

/-- The completely antisymmetric state constructed from an arbitrary orthonormal basis
`v_k = V |k⟩` obtained by applying a unitary basis change `V ∈ U(N)` (`main.tex:228`). -/
noncomputable def asymStateOfBasis {N : ℕ} (V : Matrix.unitaryGroup (Fin N) ℂ) :
    EuclideanSpace ℂ (Fin N → Fin N) :=
  (((Real.sqrt (Nat.factorial N))⁻¹ : ℝ) : ℂ) •
    ∑ σ : Equiv.Perm (Fin N), ((Equiv.Perm.sign σ : ℤ) : ℂ) •
      tensorPowerVec (fun k ↦ Cslib.Quantum.unitaryEquiv V (Cslib.Quantum.ket (σ k)))

/-- Constructing `|ASYM⟩` in any orthonormal basis `V |k⟩` (`V ∈ U(N)`) yields `det(V) · |ASYM⟩`,
differing from `|ASYM⟩` only by the global phase `det(V)` (`main.tex:228`). -/
theorem asymStateOfBasis_eq_det_smul {N : ℕ} (V : Matrix.unitaryGroup (Fin N) ℂ) :
    asymStateOfBasis V = (V : Matrix (Fin N) (Fin N) ℂ).det • asymState N := by
  rw [asymStateOfBasis, asymState, smul_comm]
  congr 1
  have h : (∑ σ : Equiv.Perm (Fin N), ((Equiv.Perm.sign σ : ℤ) : ℂ) •
      tensorPowerVec (fun k ↦ Cslib.Quantum.unitaryEquiv V (Cslib.Quantum.ket (σ k)))) =
      ∑ σ : Equiv.Perm (Fin N), ((Equiv.Perm.sign σ : ℤ) : ℂ) •
        tensorPowerVec (fun k ↦ WithLp.toLp 2
          ((V : Matrix (Fin N) (Fin N) ℂ) *ᵥ (Cslib.Quantum.ket (σ k)).ofLp)) := by
    refine sum_congr rfl fun σ _ ↦ ?_
    rfl
  rw [h, sum_sign_tensorPowerVec_mulVec_ket]

/-- The physical quantum state (rank-1 projector `|ψ⟩⟨ψ|`) of `asymStateOfBasis V` is strictly
independent of the orthonormal basis `V ∈ U(N)` (`main.tex:228`). -/
theorem asymStateOfBasis_projector_eq {N : ℕ} (V : Matrix.unitaryGroup (Fin N) ℂ)
    (u w : Fin N → Fin N) :
    (asymStateOfBasis V).ofLp u * star ((asymStateOfBasis V).ofLp w) =
      (asymState N).ofLp u * star ((asymState N).ofLp w) := by
  rw [asymStateOfBasis_eq_det_smul]
  have hdet : (V : Matrix (Fin N) (Fin N) ℂ).det *
      star (V : Matrix (Fin N) (Fin N) ℂ).det = 1 :=
    (Matrix.det_of_mem_unitary V.2).2
  simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, star_mul]
  calc (V : Matrix (Fin N) (Fin N) ℂ).det * (asymState N).ofLp u *
        (star ((asymState N).ofLp w) * star (V : Matrix (Fin N) (Fin N) ℂ).det)
      = ((V : Matrix (Fin N) (Fin N) ℂ).det * star (V : Matrix (Fin N) (Fin N) ℂ).det) *
          ((asymState N).ofLp u * star ((asymState N).ofLp w)) := by ring
    _ = (asymState N).ofLp u * star ((asymState N).ofLp w) := by rw [hdet, one_mul]

/-- A vector `ψ ∈ (ℂ^N)^{⊗ N}` is completely antisymmetric if permuting its `N` tensor factors
by `σ ∈ S_N` multiplies `ψ` by `sgn(σ)`. -/
def IsCompletelyAntisymmetric {N : ℕ} (ψ : EuclideanSpace ℂ (Fin N → Fin N)) : Prop :=
  ∀ (w : Fin N → Fin N) (σ : Equiv.Perm (Fin N)),
    ψ.ofLp (w ∘ σ) = ((Equiv.Perm.sign σ : ℤ) : ℂ) * ψ.ofLp w

/-- `|ASYM⟩` is completely antisymmetric. -/
theorem isCompletelyAntisymmetric_asymState (N : ℕ) :
    IsCompletelyAntisymmetric (asymState N) := by
  intro w σ
  simp only [asymState_apply, leviCivita_comp_perm]
  ring

/-- The completely antisymmetric subspace of `(ℂ^N)^{⊗ N}` is one-dimensional: every completely
antisymmetric vector is a scalar multiple of `|ASYM⟩` ("*the* completely antisymmetric state",
`main.tex:228`). -/
theorem eq_smul_asymState_of_isCompletelyAntisymmetric {N : ℕ}
    {ψ : EuclideanSpace ℂ (Fin N → Fin N)} (hψ : IsCompletelyAntisymmetric ψ) :
    ψ = (((Real.sqrt (Nat.factorial N) : ℝ) : ℂ) * ψ.ofLp id) • asymState N := by
  ext w
  simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, asymState_apply]
  have hcancel : ((Real.sqrt (Nat.factorial N) : ℝ) : ℂ) *
      (((Real.sqrt (Nat.factorial N))⁻¹ : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, mul_inv_cancel₀
      (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos N))).ne', Complex.ofReal_one]
  have hsimpl : ((Real.sqrt (Nat.factorial N) : ℝ) : ℂ) * ψ.ofLp id *
      ((((Real.sqrt (Nat.factorial N))⁻¹ : ℝ) : ℂ) * leviCivita w) =
      leviCivita w * ψ.ofLp id := by
    calc ((Real.sqrt (Nat.factorial N) : ℝ) : ℂ) * ψ.ofLp id *
          ((((Real.sqrt (Nat.factorial N))⁻¹ : ℝ) : ℂ) * leviCivita w)
        = (((Real.sqrt (Nat.factorial N) : ℝ) : ℂ) *
            (((Real.sqrt (Nat.factorial N))⁻¹ : ℝ) : ℂ)) * (leviCivita w * ψ.ofLp id) := by ring
      _ = leviCivita w * ψ.ofLp id := by rw [hcancel, one_mul]
  rw [hsimpl]
  by_cases hw : Function.Bijective w
  · let σ : Equiv.Perm (Fin N) := Equiv.ofBijective w hw
    have hweq : w = id ∘ σ := rfl
    have hid : (id ∘ fun k ↦ σ k) = fun k ↦ σ k := rfl
    rw [hweq, hψ id σ, hid, leviCivita_perm]
  · rw [leviCivita_eq_zero_of_not_bijective hw, zero_mul]
    have hnotinj : ¬ Function.Injective w := fun hinj ↦
      hw ((Finite.injective_iff_bijective).mp hinj)
    rw [Function.Injective] at hnotinj
    push Not at hnotinj
    obtain ⟨a, b, hab, hne⟩ := hnotinj
    have hswap_eq : w ∘ Equiv.swap a b = w := by
      funext k
      simp only [Function.comp_apply]
      by_cases hka : k = a
      · subst hka; simp [hab]
      · by_cases hkb : k = b
        · subst hkb; simp [hab]
        · simp [Equiv.swap_apply_of_ne_of_ne hka hkb]
    have hneg := hψ w (Equiv.swap a b)
    rw [hswap_eq, Equiv.Perm.sign_swap hne] at hneg
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul] at hneg
    have htwo : (2 : ℂ) * ψ.ofLp w = 0 := by linear_combination hneg
    exact (mul_eq_zero.mp htwo).resolve_left two_ne_zero

end Papers.arxiv_2504_07497
